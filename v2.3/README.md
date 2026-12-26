# AIClimateFoodSecurity — supplementary artifact (v2.3)

Supplementary material for the manuscript:

> **The Tail Trade-Off: Climate-Smart Technology, Catastrophic Risk, and
> Smallholder Food Security**
>
> Anonymous Author
> Anonymous affiliation

This is the minimal reproduction package for the paper's formal and numerical
claims. It contains only the files needed to inspect, rebuild, or rerun the
core results; the manuscript body, the submission package, Supplementary
Appendices A–C (shipped separately with the submission), the frozen v1
methodology artifact (available in the public repository), panel reports, and
revision plans are excluded.

## What is included

- `project/Models/AIClimateFoodSecurity.lean` — the v2.3 Lean finite-state
  tail-risk model.
- `project/Models.lean`, `lakefile.toml`, `lake-manifest.json`,
  `lean-toolchain`, `env.sh`, `verify.sh` — the build configuration.
- `project/README.md` — build notes and the verified-declaration map.
- `project/DECLARATIONS.md` — the Lean declaration inventory.
- `project/CITATION.cff` — citation metadata.
- `project/verification/model-check.log`,
  `project/verification/axioms.log` — the recorded Lean verification and
  axiom logs.
- `project/simulations/scenario-tail-risk.json` — the pinned calibration
  scenario.
- `project/simulations/results/scenario-tail-risk.json` — the recorded
  results, with engine, seed, scenario hash, and Lean model hash.
- `project/simulations/tail_risk.py` — the registered QuantEcon recipe
  (copied from the workspace recipe).
- `project/simulations/frontier_figure.py` — the Figure 1 generator.
- `requirements.txt`, `BUILD_INFO.json`, `MANIFEST.sha256` — environment and
  package metadata.

Every Markdown document in this package has a PDF companion for reviewer
convenience. The generated simulation report and the Figure 1 PNG are omitted
to keep the package minimal; both can be regenerated from the scenario,
recipe, results, and `frontier_figure.py`.

The artifact is supplementary and has no DOI. It does not contain the
manuscript body, the submission package, or internal review material.

## Verify the Lean core

```bash
cd project
source env.sh
lake build
./verify.sh
```

The recorded logs in `project/verification/` report 0 errors, 0 `sorry`, and
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
build depends on the EconLean workspace Mathlib path; an external reader
cannot rebuild it from this package alone without that checkout. The paper
does not claim independent reproducibility.

## Reproduce the calibration

The recipe is run through the pinned QuantEcon environment in the workspace:

```bash
cd <workspace>
.claude/skills/econ-simulation/scripts/simulate.sh \
  projects/AIClimateFoodSecurity/simulations/scenario-tail-risk.json \
  --out projects/AIClimateFoodSecurity/simulations/results/scenario-tail-risk.json \
  --report projects/AIClimateFoodSecurity/simulations/report-tail-risk.md
```

The recorded results were produced with QuantEcon.py 0.11.4, NumPy 2.4.3, and
SciPy 1.16.3 (see `requirements.txt`). The recipe is deterministic; the seed
is 20261031. The evidence class is `numerical-illustration`, not an empirical
estimate and not a Lean proof.

The paper's numbers are the recorded results, not a recalibration. The v2.3
accounting adds `credit_accounting` and `premium_convention` outputs; the
`principal_as_cost` row is an accounting artifact, not a model variant.
