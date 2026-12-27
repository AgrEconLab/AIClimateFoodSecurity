# AIClimateFoodSecurity — supplementary artifact (v2.3)

Supplementary material for the manuscript:

> **The Tail Trade-Off: Climate-Smart Technology, Catastrophic Risk, and
> Smallholder Food Security**
>
> Anonymous Author
> Anonymous affiliation

This is the minimal review package for the paper's formal and numerical
claims. It contains only the files needed to inspect the Lean statements and
the calibrated results; the manuscript body, the submission package,
Supplementary Appendices A–C (shipped separately with the submission), the Lake
build configuration, other PDF companions, panel reports, and revision plans
are excluded. `README.pdf` is a PDF version of this file.

## Contents

- `README.pdf` — PDF version of this README.
- `project/Models/AIClimateFoodSecurity.lean` — the v2.3 Lean finite-state
  tail-risk model.
- `project/DECLARATIONS.md` — the Lean declaration inventory.
- `project/verification/model-check.log`,
  `project/verification/axioms.log` — the recorded Lean verification and
  axiom logs.
- `project/simulations/scenario-tail-risk.json` — the pinned calibration
  scenario.
- `project/simulations/results/scenario-tail-risk.json` — the recorded
  results, with engine, seed, scenario hash, and Lean model hash.
- `project/simulations/tail_risk.py` — the QuantEcon recipe that produces the
  recorded results.
- `project/README.md` — the model summary and the verified-declaration list.
- `requirements.txt`, `BUILD_INFO.json`, `MANIFEST.sha256` — environment and
  package metadata.

## Verification and scope

The recorded Lean logs report 0 errors, 0 `sorry`, and only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The Lean check covers the
finite-state algebra under the stated assumptions; the insurance cross-partial,
the credit accounting, and the policy comparison are paper-level results
checked symbolically and numerically. The Lean build depends on the pinned
EconLean workspace Mathlib path, so the Lake build configuration is not
included in this review package and the paper does not claim standalone
reproducibility.

The recorded results were produced with QuantEcon.py 0.11.4, NumPy 2.4.3, and
SciPy 1.16.3 (see `requirements.txt`). The recipe is deterministic; the seed is
20261031. The evidence class is `numerical-illustration`, not an empirical
estimate and not a Lean proof. The `principal_as_cost` row is an accounting
check, not a model variant.

The artifact is supplementary and has no DOI. To check file integrity:

```bash
sha256sum -c MANIFEST.sha256
```
