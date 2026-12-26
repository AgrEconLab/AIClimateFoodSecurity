# Tail-shaped adaptation and smallholder food security

A finite-state Lean 4 model of a climate-smart technology with three channels:
a mean yield gain, a capped moderate-risk reduction, and a convex
tail-amplification term. The model formalizes the state-contingent
single-crossing gain, the net-income shortfall probability, and the exact
decomposition of the probability change into a distribution effect and a cost
effect.

## Model

For climate state \(i\) with damage index \(g_i\), adoption intensity \(a\),
and parameters \(\mu_0, m, \sigma_0, s, t, \kappa, c, \bar N, \lambda\), yield
and net income are

$$
Y(a,i)=\mu_0+ma-\sigma_0 g_i+sa\min\{g_i,\kappa\}-ta\,h(g_i),
\qquad
N(a,i)=Y(a,i)-c\,a^2,
$$

and the shortfall below the subsistence line is
\(D(a,i)=\max\{\bar N-N(a,i),0\}\), with the convex tail function
\(h(g)=\max\{g-\kappa,0\}^2\). The objective is the below-target criterion
\(U(a)=\mathbb E[N]-\lambda\,\mathbb E[D]\). The state-contingent gain per
unit of adoption is \(\phi(g)=m+s\min\{g,\kappa\}-t\,h(g)\); `TailCrossing`
records the discrete crossing state, and the crossing yield is independent
of \(a\). In the Lean source these are the model fields `M.μ0`, `M.m`,
`M.σ0`, `M.g`, `M.s`, `M.κ`, `M.t`, `M.h`, `M.c`, `M.Nbar`, and `M.lam`.

## What is verified

- `yield_eq_add_phi`, `yield_zero`, `yield_zero_strictAnti`,
  `yield_at_crossing`;
- `yield_gain_below_crossing`, `yield_loss_above_crossing`;
- `prob_shortfall_eq_at` (the net-income threshold is the cost-shifted yield
  threshold);
- `prob_shortfall_distribution_effect`,
  `prob_shortfall_distribution_effect_below`, `prob_shortfall_cost_effect`;
- `prob_shortfall_decomposition` (an algebraic identity, not a substantive
  theorem).

The Lean check covers the finite-state algebra under the stated assumptions.
It does not validate the assumptions, the continuous single-crossing condition,
or the economic interpretation. The insurance cross-partial, the credit
accounting, and the policy comparison are paper-level results checked
symbolically and numerically; they are not Lean theorems.

## Build and verify

Place `projects/AIClimateFoodSecurity/` in an EconLean workspace with the
pinned `mathlib4-master/` checkout next to `projects/`, then:

```bash
cd projects/AIClimateFoodSecurity
source env.sh
lake build
./verify.sh
```

The project has a seeded manifest and links the workspace Mathlib package
cache, so it builds offline. Do not run `lake update` while `.lake/packages`
is linked.

## Layout

- `Models/AIClimateFoodSecurity.lean` — the tail-risk model and lemmas.
- `Models.lean` — aggregator.
- `verification/` — model-check and axiom logs.
- `simulations/` — scenario, recorded results, QuantEcon recipe, and figure
  generator.
- `CITATION.cff` — citation metadata.
