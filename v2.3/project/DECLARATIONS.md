# Lean declaration inventory

Source: `Models/AIClimateFoodSecurity.lean`
SHA-256: `3800d29c7bd681be4f056d606db01f875b3364a00ef2b1f8956b82cbaee4894d`

Declarations: 23 (1 structure, 11 definitions, 11 lemmas)

This inventory lists the declarations in the current tail-risk module in source order. The model-level finite-state algebra is the Lean-verified component; the paper-level insurance, credit, and policy results are proved in the supplement.

## Structure

- `AIClimateFoodSecurity.TailRisk.Model`

## Definitions

- `AIClimateFoodSecurity.TailRisk.Model.phi`
- `AIClimateFoodSecurity.TailRisk.Model.yield`
- `AIClimateFoodSecurity.TailRisk.Model.cost`
- `AIClimateFoodSecurity.TailRisk.Model.net`
- `AIClimateFoodSecurity.TailRisk.Model.shortfall`
- `AIClimateFoodSecurity.TailRisk.Model.probShortfall`
- `AIClimateFoodSecurity.TailRisk.Model.probShortfallAt`
- `AIClimateFoodSecurity.TailRisk.Model.expectedShortfall`
- `AIClimateFoodSecurity.TailRisk.Model.utility`
- `AIClimateFoodSecurity.TailRisk.Model.TailCrossing`
- `AIClimateFoodSecurity.TailRisk.Model.crossingYield`

## Lemmas

- `AIClimateFoodSecurity.TailRisk.yield_eq_add_phi`
- `AIClimateFoodSecurity.TailRisk.yield_zero`
- `AIClimateFoodSecurity.TailRisk.yield_zero_strictAnti`
- `AIClimateFoodSecurity.TailRisk.yield_at_crossing`
- `AIClimateFoodSecurity.TailRisk.yield_gain_below_crossing`
- `AIClimateFoodSecurity.TailRisk.yield_loss_above_crossing`
- `AIClimateFoodSecurity.TailRisk.prob_shortfall_eq_at`
- `AIClimateFoodSecurity.TailRisk.prob_shortfall_distribution_effect`
- `AIClimateFoodSecurity.TailRisk.prob_shortfall_distribution_effect_below`
- `AIClimateFoodSecurity.TailRisk.prob_shortfall_cost_effect`
- `AIClimateFoodSecurity.TailRisk.prob_shortfall_decomposition`
