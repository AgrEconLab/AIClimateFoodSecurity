"""Tail-shaped technology, catastrophic insurance, and smallholder food security.

This recipe is the numerical companion to
`projects/AIClimateFoodSecurity/Models/AIClimateFoodSecurity.lean` and the v2
theory brief.
It computes a calibrated illustration of the tail-shape mechanism:

- a mixed moderate/catastrophic damage distribution;
- a technology with a mean gain, a capped moderate-risk reduction, and a
  convex tail amplification;
- a catastrophic insurance contract with a loaded premium inside the
  liquidity constraint and an indemnity inside income;
- adoption and coverage chosen jointly by a farmer with liquid wealth.

The recipe is data-driven: every parameter is read from the scenario JSON.
All results are `numerical-illustration`, never estimates or Lean proofs.
"""

from __future__ import annotations

from typing import Any

import numpy as np
from scipy.stats import gamma

from .common import (
    RecipeError,
    as_float,
    as_int,
    optional,
    require,
)


LABEL = "numerical-illustration"


def _states(distribution: dict[str, Any]) -> tuple[np.ndarray, np.ndarray]:
    n_mod = as_int(
        distribution.get("n_moderate", 8),
        "distribution.n_moderate",
        minimum=2,
        maximum=200,
    )
    shape = as_float(distribution["moderate_shape"], "distribution.moderate_shape")
    scale = as_float(distribution["moderate_scale"], "distribution.moderate_scale")
    p_cat = as_float(distribution["p_cat"], "distribution.p_cat")
    g_cat = as_float(distribution["g_cat"], "distribution.g_cat")
    if not 0.0 < p_cat < 1.0:
        raise RecipeError("distribution.p_cat must be in (0,1)")
    if g_cat <= 0.0:
        raise RecipeError("distribution.g_cat must be positive")
    if shape <= 0.0 or scale <= 0.0:
        raise RecipeError("moderate_shape and moderate_scale must be positive")
    quantiles = (np.arange(n_mod, dtype=float) + 0.5) / n_mod
    g_mod = np.asarray(gamma.ppf(quantiles, a=shape, scale=scale), dtype=float)
    p_mod = np.full(n_mod, (1.0 - p_cat) / n_mod, dtype=float)
    g = np.concatenate([g_mod, np.asarray([g_cat], dtype=float)])
    p = np.concatenate([p_mod, np.asarray([p_cat], dtype=float)])
    order = np.argsort(g)
    g = g[order]
    p = p[order]
    if np.any(~np.isfinite(g)):
        raise RecipeError("damage grid contains a non-finite value")
    if abs(float(p.sum()) - 1.0) > 1e-10:
        raise RecipeError("state probabilities must sum to one")
    return g, p


def _params(inputs: dict[str, Any]) -> dict[str, Any]:
    distribution = require(inputs, "distribution")
    technology = require(inputs, "technology")
    preferences = require(inputs, "preferences")
    insurance = optional(inputs, "insurance", {})
    liquidity = require(inputs, "liquidity")
    grids = optional(inputs, "grids", {})
    policy = optional(inputs, "policy", {})
    if not isinstance(distribution, dict) or not isinstance(technology, dict) or not isinstance(preferences, dict):
        raise RecipeError("distribution, technology, and preferences must be objects")
    if not isinstance(liquidity, dict):
        raise RecipeError("liquidity must be an object")
    params = {
        "g_cat": as_float(distribution["g_cat"], "distribution.g_cat"),
        "p_cat": as_float(distribution["p_cat"], "distribution.p_cat"),
        "mu0": as_float(technology["mu0"], "technology.mu0"),
        "m": as_float(technology["m"], "technology.m"),
        "sigma0": as_float(technology["sigma0"], "technology.sigma0"),
        "s": as_float(technology["s"], "technology.s"),
        "t": as_float(technology["t"], "technology.t"),
        "kappa": as_float(technology["kappa"], "technology.kappa"),
        "c": as_float(technology["c"], "technology.c"),
        "Nbar": as_float(preferences["Nbar"], "preferences.Nbar"),
        "lam": as_float(preferences["lam"], "preferences.lam"),
        "rho": as_float(insurance.get("rho", 0.0), "insurance.rho"),
        "pricing": str(insurance.get("pricing", "current")).strip().lower(),
        "price": as_float(technology.get("price", 250.0), "technology.price"),
    }
    if params["pricing"] not in {"current", "reference", "index"}:
        raise RecipeError("insurance.pricing must be 'current', 'reference', or 'index'")
    params["trigger"] = as_float(
        insurance.get("trigger", params["kappa"]), "insurance.trigger"
    )
    params["basis_risk"] = as_float(
        insurance.get("basis_risk", 0.0), "insurance.basis_risk"
    )
    if params["trigger"] < 0.0:
        raise RecipeError("insurance.trigger must be nonnegative")
    if not 0.0 <= params["basis_risk"] <= 1.0:
        raise RecipeError("insurance.basis_risk must be in [0,1]")
    if params["m"] < 0 or params["s"] < 0 or params["t"] < 0:
        raise RecipeError("technology slopes must be nonnegative")
    if params["sigma0"] <= 0 or params["c"] <= 0:
        raise RecipeError("sigma0 and c must be positive")
    if params["s"] > params["sigma0"]:
        raise RecipeError("s must not exceed sigma0")
    if params["Nbar"] <= 0 or params["lam"] < 0 or params["rho"] < 0:
        raise RecipeError("Nbar, lam, and rho must be nonnegative, Nbar positive")
    W_types = liquidity.get("W_types", [0.01, 0.02, 0.30])
    shares = liquidity.get("shares", [0.5, 0.3, 0.2])
    if not isinstance(W_types, list) or not isinstance(shares, list):
        raise RecipeError("liquidity.W_types and liquidity.shares must be lists")
    if len(W_types) != len(shares):
        raise RecipeError("liquidity.W_types and liquidity.shares must have equal length")
    if abs(sum(float(x) for x in shares) - 1.0) > 1e-9:
        raise RecipeError("liquidity.shares must sum to one")
    params["W_types"] = [as_float(x, "liquidity.W_types") for x in W_types]
    params["shares"] = [as_float(x, "liquidity.shares") for x in shares]
    params["credit_line"] = as_float(
        liquidity.get("credit_line", 0.0), "liquidity.credit_line"
    )
    params["r_credit"] = as_float(
        liquidity.get("r_credit", 0.0), "liquidity.r_credit"
    )
    params["credit_default_prob"] = as_float(
        liquidity.get("credit_default_prob", 0.0), "liquidity.credit_default_prob"
    )
    params["credit_recovery"] = as_float(
        liquidity.get("credit_recovery", 0.0), "liquidity.credit_recovery"
    )
    params["credit_guarantee_share"] = as_float(
        liquidity.get("credit_guarantee_share", 0.0),
        "liquidity.credit_guarantee_share",
    )
    params["credit_default_states"] = str(
        liquidity.get("credit_default_states", "catastrophic")
    ).strip().lower()
    params["credit_repayment"] = str(
        liquidity.get("credit_repayment", "state_contingent")
    ).strip().lower()
    if not 0.0 <= params["credit_default_prob"] <= 1.0:
        raise RecipeError("credit_default_prob must be in [0,1]")
    if not 0.0 <= params["credit_recovery"] <= 1.0:
        raise RecipeError("credit_recovery must be in [0,1]")
    if not 0.0 <= params["credit_guarantee_share"] <= 1.0:
        raise RecipeError("credit_guarantee_share must be in [0,1]")
    if params["credit_default_states"] not in {"catastrophic", "tail", "none"}:
        raise RecipeError(
            "liquidity.credit_default_states must be 'catastrophic', 'tail', or 'none'"
        )
    if params["credit_repayment"] not in {
        "state_contingent",
        "full_repayment",
        "grant",
        "principal_as_cost",
    }:
        raise RecipeError(
            "liquidity.credit_repayment must be 'state_contingent', "
            "'full_repayment', 'grant', or 'principal_as_cost'"
        )
    params["a_points"] = as_int(grids.get("a_points", 801), "grids.a_points", minimum=51)
    params["iota_points"] = as_int(
        grids.get("iota_points", 101), "grids.iota_points", minimum=3
    )
    params["t_grid"] = [as_float(x, "grids.t_grid") for x in grids.get("t_grid", [0.0, 0.1, 0.2, 0.3, 0.4])]
    params["Nbar_grid"] = [as_float(x, "grids.Nbar_grid") for x in grids.get("Nbar_grid", [1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0])]
    params["trigger_grid"] = [
        as_float(x, "grids.trigger_grid")
        for x in grids.get("trigger_grid", [0.5, 0.6, 0.7, 0.8])
    ]
    params["premium_subsidy"] = as_float(
        policy.get("premium_subsidy", 0.0), "policy.premium_subsidy"
    )
    params["cost_subsidy"] = as_float(
        policy.get("cost_subsidy", 0.0), "policy.cost_subsidy"
    )
    params["policy_W"] = as_float(policy.get("policy_W", 0.01), "policy.policy_W")
    return params


def _grid(g: np.ndarray, p: np.ndarray, adoption: np.ndarray, iota: float,
          W: float, params: dict[str, Any], policy: dict[str, float]) -> dict[str, Any]:
    """Evaluate one coverage level over an adoption grid."""
    a = np.atleast_1d(np.asarray(adoption, dtype=float))
    m = params["m"]
    sigma0 = params["sigma0"]
    s = params["s"]
    t = params["t"]
    kappa = params["kappa"]
    c = params["c"]
    Nbar = params["Nbar"]
    lam = params["lam"]
    rho = params["rho"]
    price = params["price"]
    premium_subsidy = policy.get("premium_subsidy", 0.0)
    cost_subsidy = policy.get("cost_subsidy", 0.0)
    credit_line = policy.get("credit_line", 0.0)
    r_credit = policy.get("r_credit", 0.0)
    c_paid = c * (1.0 - cost_subsidy)

    h = np.maximum(g - kappa, 0.0) ** 2
    capped = np.minimum(g, kappa)
    # shapes: (na, n)
    yields = (
        (params["mu0"] + m * a)[:, None]
        - sigma0 * g[None, :]
        + s * a[:, None] * capped[None, :]
        - t * a[:, None] * h[None, :]
    )
    cost = c_paid * a ** 2
    net = yields - cost[:, None]
    shortfall = np.maximum(Nbar - net, 0.0)
    trigger = params.get("trigger", kappa)
    insured = g > trigger
    tail_loss = shortfall @ (p * insured)
    # Reference-loss pricing: the insurer cannot observe adoption and prices
    # the no-adoption tail loss. The current-pricing mode prices the farmer's
    # induced loss, which is the observable-adoption benchmark.
    yields0 = params["mu0"] - sigma0 * g
    shortfall0 = np.maximum(Nbar - yields0, 0.0)
    tail_loss0 = float(shortfall0 @ (p * insured))
    pricing = params.get("pricing", "current")
    if pricing in {"reference", "index"}:
        premium_full = np.full_like(a, (1.0 + rho) * iota * tail_loss0)
    else:
        premium_full = (1.0 + rho) * iota * tail_loss
    premium_paid = (1.0 - premium_subsidy) * premium_full
    basis = params.get("basis_risk", 0.0)
    own_insured = shortfall * insured[None, :]
    reference_insured = shortfall0[None, :] * insured[None, :]
    if pricing == "index":
        # Pure index: the payout is the reference loss, independent of adoption.
        indemnity = iota * reference_insured
        insured_loss = tail_loss0
    else:
        # Basis-risk weighting: beta=0 is own-loss coverage, beta=1 is the
        # reference/index payout. Intermediate values mix the two.
        indemnity = iota * ((1.0 - basis) * own_insured + basis * reference_insured)
        insured_loss = (1.0 - basis) * tail_loss + basis * tail_loss0
    borrow = np.maximum(0.0, cost + premium_paid - W)
    recovery = params["credit_recovery"]
    guarantee_share = params["credit_guarantee_share"]
    # Default is a contractual event, not an income test: the public guarantee
    # is triggered in the catastrophic atom ('catastrophic'), in every insured
    # tail state ('tail'), or never ('none').
    default_mode = params.get("credit_default_states", "catastrophic")
    if default_mode == "tail":
        default_mask = insured.copy()
    elif default_mode == "none":
        default_mask = np.zeros_like(insured, dtype=bool)
    else:
        default_mask = g >= params["g_cat"] - 1e-12
    default_prob = float(p @ default_mask)
    # Loan accounting. The principal B = max{0, k(a)+pi-W} finances an outlay
    # that is already deducted from net income, so the principal cancels in the
    # non-default states and the only private cost is the interest rB. In the
    # default state the farmer repays neither interest nor principal; the
    # written-off principal net of recovery, (1-m)B, stays with the farmer as a
    # transfer financed by the guarantee. 'principal_as_cost' is the reviewer
    # accounting artifact that charges (1+r)B on top of the deducted outlay; it
    # double counts the principal and is reported only as a sensitivity.
    repayment = params.get("credit_repayment", "state_contingent")
    if repayment == "grant":
        interest_state = np.zeros_like(net)
        forgiven_state = np.zeros_like(net)
        credit_guarantee = np.zeros_like(a)
    elif repayment == "full_repayment":
        interest_state = np.broadcast_to(
            (r_credit * borrow)[:, None], net.shape
        ).copy()
        forgiven_state = np.zeros_like(net)
        credit_guarantee = np.zeros_like(a)
    elif repayment == "principal_as_cost":
        interest_state = np.where(
            default_mask[None, :], 0.0, ((1.0 + r_credit) * borrow)[:, None]
        )
        forgiven_state = np.zeros_like(net)
        credit_guarantee = (
            guarantee_share * default_prob * (1.0 - recovery) * borrow * price
        )
    else:
        interest_state = np.where(
            default_mask[None, :], 0.0, (r_credit * borrow)[:, None]
        )
        forgiven_state = np.where(
            default_mask[None, :], ((1.0 - recovery) * borrow)[:, None], 0.0
        )
        credit_guarantee = (
            guarantee_share * default_prob * (1.0 - recovery) * borrow * price
        )
    net_insured = net + indemnity - premium_paid[:, None] - interest_state + forgiven_state
    shortfall_insured = np.maximum(Nbar - net_insured, 0.0)

    expected_net = net_insured @ p
    expected_yield = yields @ p
    expected_shortfall = shortfall_insured @ p
    gross_shortfall = shortfall @ p
    shortfall_prob = (net_insured < Nbar).astype(float) @ p
    utility = expected_net - lam * expected_shortfall
    expected_interest = interest_state @ p
    expected_forgiveness = forgiven_state @ p
    fiscal_cost = (
        premium_subsidy * premium_full + cost_subsidy * c * a ** 2
    ) * price
    # The insurer's expected deficit: the indemnity cost minus the premium
    # revenue. Under reference pricing this is the cost of underpricing the
    # induced tail; under current pricing it is the negative of the loading.
    insurer_deficit = iota * insured_loss - premium_full
    public_cost = (
        fiscal_cost
        + np.maximum(0.0, insurer_deficit) * price
        + credit_guarantee
    )
    # Regime diagnostics: a state is insured only when coverage is positive.
    # At iota = 0 every state is uninsured, so the wealth-convention metric is
    # the total shortfall probability, not the non-tail subset.
    coverage = np.asarray(iota, dtype=float)
    if coverage.ndim == 0:
        coverage = np.full_like(a, float(coverage))
    covered = np.broadcast_to(insured[None, :], net.shape) & (coverage[:, None] > 0)
    uninsured_matrix = ~covered
    below_after = net_insured < Nbar
    # The no-premium counterfactual keeps the credit service and the indemnity
    # but removes the premium from the income statement; it measures the
    # frequency effect that is not created by the premium accounting.
    net_no_premium = net + indemnity - interest_state + forgiven_state
    below_before = net_no_premium < Nbar
    if np.any(uninsured_matrix):
        insured_min = np.where(covered, shortfall_insured, np.inf).min(axis=1)
        insured_min = np.where(covered.any(axis=1), insured_min, 0.0)
        uninsured_margin = np.where(
            uninsured_matrix, net_insured - Nbar, np.inf
        ).min(axis=1)
        uninsured_margin = np.where(
            uninsured_matrix.any(axis=1), uninsured_margin, 0.0
        )
        uninsured_below = np.sum(below_after & uninsured_matrix, axis=1)
        uninsured_pushed = np.sum(
            (below_after & ~below_before) & uninsured_matrix, axis=1
        )
    else:
        insured_min = np.zeros_like(a)
        uninsured_margin = np.zeros_like(a)
        uninsured_below = np.zeros_like(a)
        uninsured_pushed = np.zeros_like(a)
    p_insured_shortfall = (below_after & covered) @ p
    p_uninsured_shortfall = (below_after & uninsured_matrix) @ p
    p_uninsured_pushed = ((below_after & ~below_before) & uninsured_matrix) @ p
    p_no_premium = below_before @ p
    feasible = (
        (borrow <= credit_line + 1e-12)
        & (cost + premium_paid <= W + credit_line + 1e-12)
    )
    return {
        "adoption": a,
        "expected_yield": expected_yield,
        "expected_net": expected_net,
        "expected_shortfall": expected_shortfall,
        "gross_shortfall": gross_shortfall,
        "shortfall_prob": shortfall_prob,
        "shortfall_prob_insured": p_insured_shortfall,
        "shortfall_prob_uninsured": p_uninsured_shortfall,
        "shortfall_prob_no_premium": p_no_premium,
        "utility": utility,
        "cost": cost,
        "premium_full": premium_full,
        "premium_paid": premium_paid,
        "interest": expected_interest,
        "forgiveness": expected_forgiveness,
        "default_probability": np.full_like(a, default_prob),
        "credit_guarantee": credit_guarantee,
        "fiscal_cost": fiscal_cost,
        "insurer_deficit": insurer_deficit,
        "public_cost": public_cost,
        "regime_insured_min": insured_min,
        "regime_uninsured_margin": uninsured_margin,
        "regime_uninsured_below": uninsured_below,
        "regime_uninsured_pushed": uninsured_pushed,
        "regime_insured_shortfall_mass": p_insured_shortfall,
        "regime_uninsured_below_mass": p_uninsured_shortfall,
        "regime_uninsured_pushed_mass": p_uninsured_pushed,
        "price": np.full_like(a, price),
        "feasible": feasible,
    }


def _row(values: dict[str, Any], index: int, label: str, iota: float) -> dict[str, Any]:
    return {
        "label": label,
        "iota": float(iota),
        "adoption": float(values["adoption"][index]),
        "expected_yield": float(values["expected_yield"][index]),
        "expected_net": float(values["expected_net"][index]),
        "expected_shortfall": float(values["expected_shortfall"][index]),
        "gross_shortfall": float(values["gross_shortfall"][index]),
        "shortfall_prob": float(values["shortfall_prob"][index]),
        "utility": float(values["utility"][index]),
        "cost": float(values["cost"][index]),
        "premium_full": float(values["premium_full"][index]),
        "premium_paid": float(values["premium_paid"][index]),
        "interest": float(values["interest"][index]),
        "forgiveness": float(values["forgiveness"][index]),
        "default_probability": float(values["default_probability"][index]),
        "credit_guarantee_usd": float(values["credit_guarantee"][index]),
        "fiscal_cost": float(values["fiscal_cost"][index]),
        "insurer_deficit": float(values["insurer_deficit"][index]),
        "insurer_deficit_usd": float(values["insurer_deficit"][index] * values["price"][index]),
        "public_cost_usd": float(values["public_cost"][index]),
        "shortfall_prob_wealth": float(values["shortfall_prob_uninsured"][index]),
        "shortfall_prob_gross": float(values["shortfall_prob_no_premium"][index]),
        "p_insured_shortfall": float(values["shortfall_prob_insured"][index]),
        "p_uninsured_pushed": float(values["regime_uninsured_pushed_mass"][index]),
        "regime_insured_min": float(values["regime_insured_min"][index]),
        "regime_uninsured_margin": float(values["regime_uninsured_margin"][index]),
        "regime_uninsured_below": float(values["regime_uninsured_below"][index]),
        "regime_uninsured_pushed": float(values["regime_uninsured_pushed"][index]),
        "feasible": bool(values["feasible"][index]),
    }


def _best(values: dict[str, Any], label: str, iota: float) -> dict[str, Any] | None:
    masked = np.where(values["feasible"], values["utility"], -np.inf)
    if not np.any(np.isfinite(masked)):
        return None
    index = int(np.argmax(masked))
    return _row(values, index, label, iota)


def _best_fixed(g: np.ndarray, p: np.ndarray, W: float, params: dict[str, Any],
                policy: dict[str, float], label: str, **overrides: Any) -> dict[str, Any] | None:
    params = dict(params)
    params.update(overrides)
    adoption = np.linspace(0.0, 1.0, params["a_points"])
    values = _grid(g, p, adoption, float(policy.get("iota", 0.0)), W, params, policy)
    return _best(values, label, float(policy.get("iota", 0.0)))


def _best_joint(g: np.ndarray, p: np.ndarray, W: float, params: dict[str, Any],
                policy: dict[str, float], label: str, **overrides: Any) -> dict[str, Any] | None:
    params = dict(params)
    params.update(overrides)
    adoption = np.linspace(0.0, 1.0, params["a_points"])
    iota_grid = np.linspace(0.0, 1.0, params["iota_points"])
    best: dict[str, Any] | None = None
    for iota in iota_grid:
        values = _grid(g, p, adoption, float(iota), W, params, policy)
        row = _best(values, label, float(iota))
        if row is not None and (best is None or row["utility"] > best["utility"]):
            best = row
    return best


def _no_technology(g: np.ndarray, p: np.ndarray, params: dict[str, Any]) -> dict[str, Any]:
    policy = {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    values = _grid(g, p, np.asarray([0.0]), 0.0, 0.0, params, policy)
    return _row(values, 0, "no_technology", 0.0)


def _divergence_grid(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                     no_tech: dict[str, Any]) -> list[dict[str, Any]]:
    """Technology-only effects relative to the no-technology row at the same Nbar."""
    rows = []
    policy = {"credit_line": 0.0, "r_credit": 0.0,
              "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    for Nbar in params["Nbar_grid"]:
        local_params = dict(params)
        local_params["Nbar"] = float(Nbar)
        local_no = _no_technology(g, p, local_params)
        for t in params["t_grid"]:
            row = _best_fixed(
                g, p, 0.30, params, policy, "technology_only", Nbar=Nbar, t=t,
            )
            if row is None:
                continue
            probability_change = row["shortfall_prob"] - local_no["shortfall_prob"]
            depth_change = row["expected_shortfall"] - local_no["expected_shortfall"]
            probability_down = probability_change < -1e-12
            depth_up = depth_change > 1e-12
            probability_up = probability_change > 1e-12
            depth_down = depth_change < -1e-12
            if probability_down and depth_up:
                direction = "probability_down_depth_up"
            elif probability_up and depth_down:
                direction = "probability_up_depth_down"
            elif probability_down and depth_down:
                direction = "both_down"
            elif probability_up and depth_up:
                direction = "both_up"
            else:
                direction = "neutral"
            rows.append({
                "Nbar": float(Nbar),
                "t": float(t),
                "adoption": row["adoption"],
                "shortfall_prob": row["shortfall_prob"],
                "probability_change": probability_change,
                "expected_shortfall": row["expected_shortfall"],
                "depth_change": depth_change,
                "probability_up": bool(probability_up),
                "probability_down": bool(probability_down),
                "depth_up": bool(depth_up),
                "depth_down": bool(depth_down),
                "opposite_signs": bool((probability_up and depth_down) or (probability_down and depth_up)),
                "direction": direction,
            })
    return rows


def _policy_rows(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                 no_tech: dict[str, Any]) -> list[dict[str, Any]]:
    base_policy = {"credit_line": 0.0, "r_credit": 0.0,
                   "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    scenarios: list[tuple[str, float, dict[str, float], bool, dict[str, Any]]] = [
        ("unconstrained, technology", 0.30, dict(base_policy), False, {}),
        ("unconstrained, technology + insurance", 0.30, dict(base_policy), True, {}),
        ("constrained, technology", params["policy_W"], dict(base_policy), False, {}),
        ("constrained, technology + insurance", params["policy_W"], dict(base_policy), True, {}),
        ("constrained, technology + credit", params["policy_W"],
         {**base_policy, "credit_line": params["credit_line"], "r_credit": params["r_credit"]}, False, {}),
        ("constrained, technology + credit + insurance", params["policy_W"],
         {**base_policy, "credit_line": params["credit_line"], "r_credit": params["r_credit"]}, True, {}),
        ("constrained, technology + premium subsidy", params["policy_W"],
         {**base_policy, "premium_subsidy": params["premium_subsidy"]}, True, {}),
        ("constrained, technology + full premium subsidy", params["policy_W"],
         {**base_policy, "premium_subsidy": 1.0}, True, {}),
        ("constrained, technology + cost subsidy", params["policy_W"],
         {**base_policy, "cost_subsidy": params["cost_subsidy"]}, False, {}),
        ("poor, technology", 0.005, dict(base_policy), False, {}),
        ("poor, technology + insurance", 0.005, dict(base_policy), True, {}),
        ("poor, technology + credit", 0.005,
         {**base_policy, "credit_line": params["credit_line"], "r_credit": params["r_credit"]}, False, {}),
        ("poor, technology + credit + insurance", 0.005,
         {**base_policy, "credit_line": params["credit_line"], "r_credit": params["r_credit"]}, True, {}),
        ("poor, technology + full premium subsidy", 0.005,
         {**base_policy, "premium_subsidy": 1.0}, True, {}),
    ]
    rows = []
    for label, W, policy, joint, overrides in scenarios:
        if joint:
            row = _best_joint(g, p, W, params, policy, label, **overrides)
        else:
            row = _best_fixed(g, p, W, params, {**policy, "iota": 0.0}, label, **overrides)
        if row is None:
            continue
        row["W"] = float(W)
        row["credit_line"] = float(policy["credit_line"])
        row["premium_subsidy"] = float(policy["premium_subsidy"])
        row["cost_subsidy"] = float(policy["cost_subsidy"])
        row["fiscal_cost_per_shortfall_reduction"] = float(
            row["fiscal_cost"] / max(no_tech["expected_shortfall"] - row["expected_shortfall"], 1e-12)
        )
        row["public_cost_per_shortfall_reduction"] = float(
            row["public_cost_usd"] / max(
                no_tech["expected_shortfall"] - row["expected_shortfall"],
                1e-12,
            )
        )
        # Shadow cost of public funds: the face-value public cost scaled by a
        # multiplier. The private ranking is unchanged; the public ranking is
        # read at the stated multiplier.
        row["public_cost_usd_lambda_1_25"] = float(row["public_cost_usd"] * 1.25)
        row["public_cost_usd_lambda_1_5"] = float(row["public_cost_usd"] * 1.5)
        rows.append(row)
    return rows


def _liquidity_rows(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                    no_tech: dict[str, Any]) -> list[dict[str, Any]]:
    grid = sorted(set([0.005, 0.01, 0.02, 0.04, 0.06, 0.10, 0.20, 0.30] + list(params["W_types"])))
    rows = []
    for W in grid:
        plain = _best_fixed(
            g, p, W, params,
            {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0},
            "technology_only",
        )
        insured = _best_joint(
            g, p, W, params,
            {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0},
            "technology_insurance",
        )
        if plain is None:
            continue
        row = {
            "W": float(W),
            "adoption": plain["adoption"],
            "expected_yield": plain["expected_yield"],
            "expected_net": plain["expected_net"],
            "shortfall_prob": plain["shortfall_prob"],
            "expected_shortfall": plain["expected_shortfall"],
            "utility": plain["utility"],
            "insurance_adoption": None if insured is None else insured["adoption"],
            "insurance_coverage": None if insured is None else insured["iota"],
            "insurance_utility": None if insured is None else insured["utility"],
            "insurance_shortfall": None if insured is None else insured["expected_shortfall"],
            "insurance_probability": None if insured is None else insured["shortfall_prob"],
            "insurance_premium": None if insured is None else insured["premium_paid"],
            "insurance_deficit_usd": None if insured is None else insured["insurer_deficit_usd"],
            "depth_change": plain["expected_shortfall"] - no_tech["expected_shortfall"],
            "probability_change": plain["shortfall_prob"] - no_tech["shortfall_prob"],
        }
        rows.append(row)
    by_w = {row["W"]: row for row in rows}
    type_rows = []
    for W, share in zip(params["W_types"], params["shares"]):
        if W in by_w:
            type_rows.append({"W": float(W), "share": float(share), **by_w[W]})
    aggregate: dict[str, Any] = {}
    if type_rows:
        aggregate = {
            "adoption": float(sum(t["share"] * t["adoption"] for t in type_rows)),
            "expected_yield": float(sum(t["share"] * t["expected_yield"] for t in type_rows)),
            "shortfall_prob": float(sum(t["share"] * t["shortfall_prob"] for t in type_rows)),
            "expected_shortfall": float(sum(t["share"] * t["expected_shortfall"] for t in type_rows)),
            "utility": float(sum(t["share"] * t["utility"] for t in type_rows)),
            "insurance_adoption": float(sum(t["share"] * (t["insurance_adoption"] or 0.0) for t in type_rows)),
            "insurance_probability": float(sum(t["share"] * (t["insurance_probability"] or 0.0) for t in type_rows)),
            "insurance_shortfall": float(sum(t["share"] * (t["insurance_shortfall"] or 0.0) for t in type_rows)),
            "insurance_utility": float(sum(t["share"] * (t["insurance_utility"] or 0.0) for t in type_rows)),
            "insurance_premium": float(sum(t["share"] * (t["insurance_premium"] or 0.0) for t in type_rows)),
            "insurance_deficit_usd": float(sum(t["share"] * (t["insurance_deficit_usd"] or 0.0) for t in type_rows)),
        }
    return {"types": rows, "type_aggregate": type_rows, "aggregate": aggregate}


def _shares_sensitivity(liquidity: dict[str, Any],
                        params: dict[str, Any]) -> list[dict[str, Any]]:
    """Recompute the type aggregate for alternative wealth shares."""
    by_w = {row["W"]: row for row in liquidity["types"]}
    specs = [
        ("baseline", params["shares"]),
        ("bottom-heavy", [0.6, 0.3, 0.1]),
        ("middle-heavy", [0.4, 0.3, 0.3]),
        ("rich-heavy", [0.4, 0.2, 0.4]),
    ]
    keys = [
        ("technology_adoption", "adoption"),
        ("technology_probability", "shortfall_prob"),
        ("technology_shortfall", "expected_shortfall"),
        ("technology_utility", "utility"),
        ("package_adoption", "insurance_adoption"),
        ("package_probability", "insurance_probability"),
        ("package_shortfall", "insurance_shortfall"),
        ("package_utility", "insurance_utility"),
        ("package_premium", "insurance_premium"),
        ("package_deficit_usd", "insurance_deficit_usd"),
    ]
    out: list[dict[str, Any]] = []
    for label, shares in specs:
        rows = [by_w[W] for W in params["W_types"] if W in by_w]
        if len(rows) != len(shares):
            continue
        aggregate = {
            out_key: float(sum(float(s) * float(row[src_key] or 0.0)
                               for s, row in zip(shares, rows)))
            for out_key, src_key in keys
        }
        out.append({
            "label": label,
            "shares": [float(s) for s in shares],
            **aggregate,
        })
    return out


def _credit_parameter_sensitivity(g: np.ndarray, p: np.ndarray,
                                  params: dict[str, Any],
                                  base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Credit recovery and guarantee-share sensitivity at the poor/constrained rows."""
    credit_policy = {
        **base_policy,
        "credit_line": params["credit_line"],
        "r_credit": params["r_credit"],
    }
    rows: list[dict[str, Any]] = []
    for W, wealth_label in [(0.01, "constrained"), (0.005, "poor")]:
        for recovery in [0.3, 0.5, 0.7]:
            for guarantee_share in [0.5, 1.0]:
                row = _best_joint(
                    g, p, W, params, credit_policy,
                    f"{wealth_label}: q={recovery:.1f}, gamma={guarantee_share:.1f}",
                    credit_recovery=recovery,
                    credit_guarantee_share=guarantee_share,
                )
                if row is None:
                    continue
                row["W"] = float(W)
                row["wealth_type"] = wealth_label
                row["credit_recovery"] = float(recovery)
                row["credit_guarantee_share"] = float(guarantee_share)
                rows.append(row)
    return rows


def _trigger_sensitivity(g: np.ndarray, p: np.ndarray,
                         params: dict[str, Any],
                         base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Package and cross-difference over trigger levels and tail slopes.

    At trigger=kappa and full coverage the package columns are exactly
    t-invariant; lowering the trigger below kappa restores a t-gradient and a
    non-flat cross-difference U(a,1)-U(a,0).
    """
    rows: list[dict[str, Any]] = []
    adoption_grid = np.asarray([0.2, 0.4, 0.6, 0.8], dtype=float)
    for trigger in params.get("trigger_grid", [0.5, 0.6, 0.7, 0.8]):
        for t in [0.0, 0.2, 0.4, 0.6, 0.8]:
            local = dict(params)
            local["trigger"] = float(trigger)
            local["t"] = float(t)
            package = _best_joint(
                g, p, 0.30, local, base_policy,
                f"trigger={trigger:.2f},t={t:.2f}",
            )
            if package is None:
                continue
            full = _grid(g, p, adoption_grid, 1.0, 0.30, local, base_policy)
            none = _grid(g, p, adoption_grid, 0.0, 0.30, local, base_policy)
            delta = full["utility"] - none["utility"]
            rows.append({
                "trigger": float(trigger),
                "t": float(t),
                "adoption": package["adoption"],
                "coverage": package["iota"],
                "shortfall_prob": package["shortfall_prob"],
                "expected_shortfall": package["expected_shortfall"],
                "utility": package["utility"],
                "deficit_usd": package["insurer_deficit_usd"],
                "delta_utility": [float(x) for x in delta],
                "delta_slope": float(delta[-1] - delta[0]),
            })
    return rows


def _subsidy_grid(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                  base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Premium-subsidy rates for an equal-outlay comparison with credit."""
    rows: list[dict[str, Any]] = []
    for rate in [0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        row = _best_joint(
            g, p, 0.01, params,
            {**base_policy, "premium_subsidy": float(rate)},
            f"premium_subsidy={rate:.2f}",
        )
        if row is None:
            continue
        row["premium_subsidy"] = float(rate)
        rows.append(row)
    return rows


def _basis_risk_grid(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                     base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Package outcomes as the payout moves from own loss (0) to index (1)."""
    rows: list[dict[str, Any]] = []
    for basis in [0.0, 0.25, 0.5, 0.75, 1.0]:
        row = _best_joint(
            g, p, 0.30, params, base_policy,
            f"basis_risk={basis:.2f}",
            basis_risk=float(basis),
        )
        if row is None:
            continue
        row["basis_risk"] = float(basis)
        rows.append(row)
    return rows


def _threshold(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
               no_tech: dict[str, Any]) -> dict[str, Any]:
    """Smallest adoption levels at which the probability, depth, or utility improves."""
    adoption = np.linspace(0.0, 1.0, params["a_points"])
    policy = {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    values = _grid(g, p, adoption, 0.0, 0.30, params, policy)

    def first(mask: np.ndarray) -> float | None:
        if not np.any(mask):
            return None
        return float(adoption[int(np.argmax(mask))])

    a_probability = first(values["shortfall_prob"] < no_tech["shortfall_prob"] - 1e-12)
    a_depth = first(values["expected_shortfall"] < no_tech["expected_shortfall"] - 1e-12)
    a_opposite = first(
        (values["shortfall_prob"] < no_tech["shortfall_prob"] - 1e-12)
        & (values["expected_shortfall"] > no_tech["expected_shortfall"] + 1e-12)
    )
    a_utility = first(values["utility"] > no_tech["utility"] + 1e-12)

    def wealth(a: float | None) -> float | None:
        return None if a is None else float(params["c"] * a ** 2)

    return {
        "a_probability": a_probability,
        "W_probability": wealth(a_probability),
        "a_depth": a_depth,
        "W_depth": wealth(a_depth),
        "a_opposite": a_opposite,
        "W_opposite": wealth(a_opposite),
        "a_utility": a_utility,
        "W_utility": wealth(a_utility),
    }


def _sensitivity(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                 no_tech: dict[str, Any]) -> list[dict[str, Any]]:
    policy = {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    grids = {
        "m": [0.0, 0.05, 0.10, 0.15, 0.20],
        "sigma0": [0.4, 0.5, 0.6, 0.7, 0.8],
        "s": [0.0, 0.15, 0.30, 0.40, 0.50],
        "t": [0.0, 0.20, 0.40, 0.60, 0.80],
        "c": [0.10, 0.15, 0.20, 0.30, 0.40],
        "Nbar": [1.40, 1.55, 1.70, 1.85, 2.00],
        "lam": [1.0, 1.5, 2.0, 3.0, 5.0],
        "kappa": [0.5, 0.6, 0.7, 0.8, 0.9],
    }
    out = []
    for name, values_list in grids.items():
        rows = []
        for value in values_list:
            local_params = dict(params)
            local_params[name] = float(value)
            local_no = _no_technology(g, p, local_params)
            row = _best_fixed(g, p, 0.30, params, policy, "technology_only", **{name: value})
            if row is None:
                continue
            probability_change = row["shortfall_prob"] - local_no["shortfall_prob"]
            depth_change = row["expected_shortfall"] - local_no["expected_shortfall"]
            rows.append({
                "value": float(value),
                "adoption": row["adoption"],
                "shortfall_prob": row["shortfall_prob"],
                "expected_shortfall": row["expected_shortfall"],
                "utility": row["utility"],
                "probability_change": probability_change,
                "depth_change": depth_change,
                "opposite_signs": bool(
                    (probability_change > 1e-12 and depth_change < -1e-12)
                    or (probability_change < -1e-12 and depth_change > 1e-12)
                ),
            })
        if rows:
            out.append({
                "parameter": name,
                "values": rows,
                "adoption_min": min(r["adoption"] for r in rows),
                "adoption_max": max(r["adoption"] for r in rows),
                "shortfall_prob_min": min(r["shortfall_prob"] for r in rows),
                "shortfall_prob_max": max(r["shortfall_prob"] for r in rows),
                "expected_shortfall_min": min(r["expected_shortfall"] for r in rows),
                "expected_shortfall_max": max(r["expected_shortfall"] for r in rows),
                "probability_sign_flip": any(r["probability_change"] > 1e-12 for r in rows)
                and any(r["probability_change"] < -1e-12 for r in rows),
                "depth_sign_flip": any(r["depth_change"] > 1e-12 for r in rows)
                and any(r["depth_change"] < -1e-12 for r in rows),
                "opposite_signs": any(r["opposite_signs"] for r in rows),
            })
    return out


def _package_threshold(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                       no_tech: dict[str, Any]) -> dict[str, Any]:
    """Smallest adoption and wealth at which the full-coverage package improves utility/depth."""
    adoption = np.linspace(0.0, 1.0, params["a_points"])
    policy = {"credit_line": 0.0, "r_credit": 0.0,
              "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    values = _grid(g, p, adoption, 1.0, 0.30, params, policy)

    def first(mask: np.ndarray) -> float | None:
        if not np.any(mask):
            return None
        return float(adoption[int(np.argmax(mask))])

    a_utility = first(values["utility"] > no_tech["utility"] + 1e-12)
    a_depth = first(values["expected_shortfall"] < no_tech["expected_shortfall"] - 1e-12)

    def wealth(a: float | None) -> float | None:
        if a is None:
            return None
        idx = int(np.argmin(np.abs(adoption - a)))
        return float(params["c"] * a ** 2 + values["premium_paid"][idx])

    return {
        "a_utility": a_utility,
        "W_utility": wealth(a_utility),
        "a_depth": a_depth,
        "W_depth": wealth(a_depth),
        "premium": float(values["premium_paid"][0]),
    }


def _tail_parameter_sensitivity(distribution: dict[str, Any], params: dict[str, Any],
                               base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """p_cat and g_cat are not perturbations of a fixed state grid; rebuild it."""
    rows = []
    for p_cat in [0.04, 0.06, 0.08, 0.10, 0.12]:
        for g_cat in [1.8, 2.0, 2.2]:
            dist = dict(distribution)
            dist["p_cat"] = p_cat
            dist["g_cat"] = g_cat
            g, p = _states(dist)
            local_no = _no_technology(g, p, params)
            tech = _best_fixed(g, p, 0.30, params, {**base_policy, "iota": 0.0}, "technology_only")
            ins = _best_joint(g, p, 0.30, params, base_policy, "technology_insurance")
            if tech is None or ins is None:
                continue
            rows.append({
                "p_cat": float(p_cat),
                "g_cat": float(g_cat),
                "no_prob": local_no["shortfall_prob"],
                "no_es": local_no["expected_shortfall"],
                "tech_adoption": tech["adoption"],
                "tech_prob": tech["shortfall_prob"],
                "tech_es": tech["expected_shortfall"],
                "ins_adoption": ins["adoption"],
                "ins_prob": ins["shortfall_prob"],
                "ins_es": ins["expected_shortfall"],
                "ins_deficit_usd": ins["insurer_deficit_usd"],
                "prob_change": ins["shortfall_prob"] - local_no["shortfall_prob"],
                "depth_change": ins["expected_shortfall"] - local_no["expected_shortfall"],
            })
    return rows


def _sensitivity_package(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                         no_tech: dict[str, Any]) -> list[dict[str, Any]]:
    """Package (full-coverage reference-priced insurance) sensitivity."""
    policy = {"credit_line": 0.0, "r_credit": 0.0,
              "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    grids = {
        "m": [0.0, 0.05, 0.10, 0.15, 0.20],
        "sigma0": [0.4, 0.5, 0.6, 0.7, 0.8],
        "s": [0.0, 0.15, 0.30, 0.40, 0.50],
        "t": [0.0, 0.20, 0.40, 0.60, 0.80, 1.0],
        "c": [0.10, 0.15, 0.20, 0.30, 0.40],
        "Nbar": [1.40, 1.55, 1.70, 1.85, 2.00],
        "lam": [1.0, 1.5, 2.0, 3.0, 5.0],
        "kappa": [0.5, 0.6, 0.7, 0.8, 0.9],
    }
    out = []
    for name, values_list in grids.items():
        rows = []
        for value in values_list:
            local_params = dict(params)
            local_params[name] = float(value)
            local_no = _no_technology(g, p, local_params)
            row = _best_joint(g, p, 0.30, params, policy, "package", **{name: value})
            if row is None:
                continue
            probability_change = row["shortfall_prob"] - local_no["shortfall_prob"]
            depth_change = row["expected_shortfall"] - local_no["expected_shortfall"]
            rows.append({
                "value": float(value),
                "adoption": row["adoption"],
                "coverage": row["iota"],
                "shortfall_prob": row["shortfall_prob"],
                "expected_shortfall": row["expected_shortfall"],
                "utility": row["utility"],
                "premium": row["premium_paid"],
                "deficit_usd": row["insurer_deficit_usd"],
                "public_cost_usd": row["public_cost_usd"],
                "probability_change": probability_change,
                "depth_change": depth_change,
                "opposite_signs": bool(
                    (probability_change > 1e-12 and depth_change < -1e-12)
                    or (probability_change < -1e-12 and depth_change > 1e-12)
                ),
            })
        if rows:
            out.append({
                "parameter": name,
                "values": rows,
                "adoption_min": min(r["adoption"] for r in rows),
                "adoption_max": max(r["adoption"] for r in rows),
                "shortfall_prob_min": min(r["shortfall_prob"] for r in rows),
                "shortfall_prob_max": max(r["shortfall_prob"] for r in rows),
                "expected_shortfall_min": min(r["expected_shortfall"] for r in rows),
                "expected_shortfall_max": max(r["expected_shortfall"] for r in rows),
                "deficit_min": min(r["deficit_usd"] for r in rows),
                "deficit_max": max(r["deficit_usd"] for r in rows),
                "opposite_signs": any(r["opposite_signs"] for r in rows),
            })
    return out


def _rho_sensitivity(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                     base_policy: dict[str, float]) -> list[dict[str, Any]]:
    rows = []
    for rho in [0.0, 0.10, 0.20, 0.30, 0.50]:
        row = _best_joint(g, p, 0.30, params, base_policy, "technology_insurance", rho=rho)
        if row is None:
            continue
        rows.append({
            "rho": float(rho),
            "adoption": row["adoption"],
            "coverage": row["iota"],
            "shortfall_prob": row["shortfall_prob"],
            "expected_shortfall": row["expected_shortfall"],
            "utility": row["utility"],
            "premium": row["premium_paid"],
            "deficit_usd": row["insurer_deficit_usd"],
        })
    return rows


def _contract_comparison(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                         base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Own-loss/reference vs observable-adoption vs pure-index contracts."""
    rows = []
    for mode in ("current", "reference", "index"):
        row = _best_joint(g, p, 0.30, params, base_policy, mode, pricing=mode)
        if row is None:
            continue
        rows.append({
            "pricing": mode,
            "adoption": row["adoption"],
            "coverage": row["iota"],
            "shortfall_prob": row["shortfall_prob"],
            "expected_shortfall": row["expected_shortfall"],
            "utility": row["utility"],
            "premium": row["premium_paid"],
            "insurer_deficit_usd": row["insurer_deficit_usd"],
            "public_cost_usd": row["public_cost_usd"],
        })
    return rows


def _credit_accounting(g: np.ndarray, p: np.ndarray, params: dict[str, Any],
                      base_policy: dict[str, float]) -> list[dict[str, Any]]:
    """Credit accounting under alternative repayment and default conventions.

    The baseline is state-contingent: the principal finances an outlay that is
    already in net income, so it cancels in non-default states and only the
    interest is charged; the default state saves the interest and the
    un-recovered principal is a transfer financed by the guarantee.
    'principal_as_cost' charges (1+r)B on top of the deducted outlay and is the
    reviewer's double-counting artifact, reported only for comparison.
    """
    specs = [
        ("state_contingent", "catastrophic",
         "state-contingent, catastrophic default"),
        ("state_contingent", "tail", "state-contingent, tail default"),
        ("full_repayment", "none", "full repayment, no default"),
        ("grant", "none", "grant, no repayment"),
        ("principal_as_cost", "catastrophic",
         "principal charged as cost (artifact)"),
    ]
    credit_policy = {
        **base_policy,
        "credit_line": params["credit_line"],
        "r_credit": params["r_credit"],
    }
    rows: list[dict[str, Any]] = []
    for W, wealth_label in [(0.01, "constrained"), (0.005, "poor")]:
        baseline_row: dict[str, Any] | None = None
        for repayment, default_mode, tag in specs:
            row = _best_joint(
                g, p, W, params, credit_policy,
                f"{wealth_label}: {tag}",
                credit_repayment=repayment,
                credit_default_states=default_mode,
            )
            if row is None:
                continue
            row["W"] = float(W)
            row["wealth_type"] = wealth_label
            row["credit_repayment"] = repayment
            row["credit_default_states"] = default_mode
            rows.append(row)
            if repayment == "state_contingent" and default_mode == "catastrophic":
                baseline_row = row
        if baseline_row is not None:
            # The reviewer's artifact evaluated at the baseline package, not
            # re-optimized: this reproduces the reported utility loss and
            # isolates the double count.
            fixed_values = _grid(
                g, p, np.asarray([baseline_row["adoption"]], dtype=float),
                float(baseline_row["iota"]), W,
                {**params, "credit_repayment": "principal_as_cost",
                 "credit_default_states": "catastrophic"},
                credit_policy,
            )
            fixed = _row(
                fixed_values, 0,
                f"{wealth_label}: baseline package, principal as cost (artifact)",
                float(baseline_row["iota"]),
            )
            fixed["W"] = float(W)
            fixed["wealth_type"] = wealth_label
            fixed["credit_repayment"] = "principal_as_cost_fixed"
            fixed["credit_default_states"] = "catastrophic"
            fixed["baseline_adoption"] = float(baseline_row["adoption"])
            rows.append(fixed)
    return rows


def _insurance_comparison(g: np.ndarray, p: np.ndarray, params: dict[str, Any]) -> list[dict[str, Any]]:
    base_policy = {"credit_line": 0.0, "r_credit": 0.0, "premium_subsidy": 0.0, "cost_subsidy": 0.0}
    rows = []
    for t in params["t_grid"]:
        plain = _best_fixed(g, p, 0.30, params, {**base_policy, "iota": 0.0}, "technology_only", t=t)
        insured = _best_joint(g, p, 0.30, params, base_policy, "technology_insurance", t=t)
        if plain is None or insured is None:
            continue
        rows.append({
            "t": float(t),
            "adoption_no_insurance": plain["adoption"],
            "adoption_insurance": insured["adoption"],
            "adoption_change": insured["adoption"] - plain["adoption"],
            "coverage": insured["iota"],
            "premium": insured["premium_paid"],
            "shortfall_no_insurance": plain["expected_shortfall"],
            "shortfall_insurance": insured["expected_shortfall"],
            "probability_no_insurance": plain["shortfall_prob"],
            "probability_insurance": insured["shortfall_prob"],
            "utility_no_insurance": plain["utility"],
            "utility_insurance": insured["utility"],
            "relation": (
                "complement"
                if insured["adoption"] > plain["adoption"] + 1e-12
                else "substitute"
                if insured["adoption"] < plain["adoption"] - 1e-12
                else "neutral"
            ),
        })
    return rows


def aiclimate_tail_risk(inputs: dict[str, Any], seed: int) -> dict[str, Any]:
    """Run the tail-risk calibration and return JSON-safe outputs."""
    distribution = require(inputs, "distribution")
    if not isinstance(distribution, dict):
        raise RecipeError("distribution must be an object")
    g, p = _states(distribution)
    params = _params(inputs)
    no_tech = _no_technology(g, p, params)
    base_policy = {"credit_line": 0.0, "r_credit": 0.0,
                   "premium_subsidy": 0.0, "cost_subsidy": 0.0}

    technology = _best_fixed(g, p, 0.30, params, {**base_policy, "iota": 0.0}, "technology_only")
    technology_insurance = _best_joint(g, p, 0.30, params, base_policy, "technology_insurance")
    poor = _best_fixed(g, p, 0.01, params, {**base_policy, "iota": 0.0}, "poor_technology")
    poor_insurance = _best_joint(g, p, 0.01, params, base_policy, "poor_technology_insurance")
    technology_pure = _best_fixed(
        g, p, 0.30, params, {**base_policy, "iota": 0.0}, "technology_pure", t=0.0
    )
    divergence_rows = _divergence_grid(g, p, params, no_tech)
    insurance_rows = _insurance_comparison(g, p, params)
    credit_rows = _credit_accounting(g, p, params, base_policy)
    liquidity_rows = _liquidity_rows(g, p, params, no_tech)
    policy_rows = _policy_rows(g, p, params, no_tech)

    def _credit_utility(wealth: str, repayment: str, default_mode: str) -> float | None:
        for row in credit_rows:
            if (row["wealth_type"] == wealth
                    and row["credit_repayment"] == repayment
                    and row["credit_default_states"] == default_mode):
                return float(row["utility"])
        return None

    credit_state = _credit_utility("poor", "state_contingent", "catastrophic")
    credit_full = _credit_utility("poor", "full_repayment", "none")
    credit_artifact = _credit_utility("poor", "principal_as_cost", "catastrophic")

    outputs = {
        "states": {
            "damage": [float(x) for x in g],
            "probability": [float(x) for x in p],
        },
        "baseline": {
            "no_technology": no_tech,
            "technology_only": technology,
            "technology_insurance": technology_insurance,
            "poor_technology": poor,
            "poor_technology_insurance": poor_insurance,
        },
        "tail_shape": insurance_rows,
        "contract": _contract_comparison(g, p, params, base_policy),
        "divergence": divergence_rows,
        "liquidity": liquidity_rows,
        "shares_sensitivity": _shares_sensitivity(liquidity_rows, params),
        "policy": policy_rows,
        "credit_parameter_sensitivity": _credit_parameter_sensitivity(
            g, p, params, base_policy
        ),
        "trigger_sensitivity": _trigger_sensitivity(g, p, params, base_policy),
        "subsidy_grid": _subsidy_grid(g, p, params, base_policy),
        "basis_risk_grid": _basis_risk_grid(g, p, params, base_policy),
        "sensitivity": _sensitivity(g, p, params, no_tech),
        "sensitivity_package": _sensitivity_package(g, p, params, no_tech),
        "sensitivity_tail": _tail_parameter_sensitivity(distribution, params, base_policy),
        "sensitivity_rho": _rho_sensitivity(g, p, params, base_policy),
        "threshold": _threshold(g, p, params, no_tech),
        "package_threshold": _package_threshold(g, p, params, no_tech),
        "credit_accounting": credit_rows,
        "premium_convention": {
            "row": "package_W0.30",
            "status_quo_probability": no_tech["shortfall_prob"],
            "p_income": technology_insurance["shortfall_prob"],
            "p_wealth": technology_insurance["shortfall_prob_wealth"],
            "p_gross": technology_insurance["shortfall_prob_gross"],
            "p_insured_shortfall": technology_insurance["p_insured_shortfall"],
            "p_uninsured_shortfall": technology_insurance["shortfall_prob_wealth"],
            "p_uninsured_pushed": technology_insurance["p_uninsured_pushed"],
            "expected_shortfall": technology_insurance["expected_shortfall"],
            "insurer_deficit_usd": technology_insurance["insurer_deficit_usd"],
            "note": (
                "Income convention: the premium is charged against income in "
                "every state. Wealth convention: the insured states' residual "
                "premium is not a shortfall (the indemnity restores income and "
                "the premium is wealth-financed); uninsured states remain. "
                "Gross convention: no premium in the income statement."
            ),
        },
        "validation": {
            "adoption_rises_with_wealth": (
                poor_insurance is not None and technology_insurance is not None
                and poor_insurance["adoption"] < technology_insurance["adoption"]
            ),
            "technology_reduces_probability": (
                technology is not None
                and technology["shortfall_prob"] < no_tech["shortfall_prob"]
            ),
            "technology_may_deepen_expected_shortfall": any(
                row["depth_change"] > 1e-12 for row in divergence_rows
            ),
            "technology_reduces_expected_shortfall_at_t0": (
                technology_pure is not None
                and technology_pure["expected_shortfall"] < no_tech["expected_shortfall"]
            ),
            "insurance_raises_adoption_for_tail_stretch": (
                technology is not None and technology_insurance is not None
                and technology_insurance["adoption"] > technology["adoption"]
            ),
            "poor_remain_more_exposed_in_probability": (
                poor_insurance is not None
                and poor_insurance["shortfall_prob"] > no_tech["shortfall_prob"]
            ),
            "mean_yield_and_shortfall_can_diverge": any(
                row["opposite_signs"] for row in divergence_rows
            ),
            "insurance_complement_regions": sum(
                1 for row in insurance_rows if row["relation"] == "complement"
            ),
            "insurance_substitute_regions": sum(
                1 for row in insurance_rows if row["relation"] == "substitute"
            ),
            "credit_state_contingent_beats_full_repayment": (
                credit_state is not None and credit_full is not None
                and credit_state > credit_full + 1e-12
            ),
            "credit_full_repayment_beats_principal_artifact": (
                credit_full is not None and credit_artifact is not None
                and credit_full > credit_artifact + 1e-12
            ),
        },
        "diagnostics": {
            "n_states": int(g.size),
            "mean_damage": float(p @ g),
            "catastrophic_probability": float(p[-1]),
            "catastrophic_damage": float(g[-1]),
            "a_grid_points": int(params["a_points"]),
            "iota_grid_points": int(params["iota_points"]),
            "credit_repayment": params["credit_repayment"],
            "credit_default_states": params["credit_default_states"],
            "seed": int(seed),
            "label": LABEL,
        },
    }
    return {
        "outputs": outputs,
        "diagnostics": {
            "recipe": "aiclimate_tail_risk",
            "state_grid": "mixed Gamma moderate component plus a catastrophic atom",
            "optimization": "joint grid over adoption and coverage",
            "note": "calibrated illustration; not an estimate or a Lean proof",
        },
        "warnings": [],
    }
