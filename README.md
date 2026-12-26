# AIClimateFoodSecurity — replication package and Lean formalization

This repository hosts the replication materials for the manuscript:

> **The Tail Trade-Off: Climate-Smart Technology, Catastrophic Risk, and
> Smallholder Food Security**
>
> Taotao Tu, College of Economics and Management and Laboratory for Intelligent
> Food Security Governance, Huazhong Agricultural University.

## Current release: `v2.3/` (2026-12-26)

`v2.3/` is the minimal replication package for the current manuscript. It
contains only the files needed to inspect, rebuild, or rerun the core formal
and numerical results; the manuscript body, the submission package,
Supplementary Appendices A–C (shipped separately with the submission), panel
reports, and revision plans are excluded. Start at `v2.3/README.md`.

What is included:

- `v2.3/project/Models/AIClimateFoodSecurity.lean` — the v2.3 Lean finite-state
  tail-risk model.
- `v2.3/project/Models.lean`, `lakefile.toml`, `lake-manifest.json`,
  `lean-toolchain`, `env.sh`, `verify.sh` — the build configuration.
- `v2.3/project/README.md` — build notes and the verified-declaration map.
- `v2.3/project/DECLARATIONS.md` — the Lean declaration inventory.
- `v2.3/project/CITATION.cff` — citation metadata.
- `v2.3/project/verification/model-check.log` and `axioms.log` — the recorded
  Lean verification and axiom logs.
- `v2.3/project/simulations/scenario-tail-risk.json` — the pinned calibration
  scenario.
- `v2.3/project/simulations/results/scenario-tail-risk.json` — the recorded
  results, with engine, seed, scenario hash, and Lean model hash.
- `v2.3/project/simulations/tail_risk.py` — the registered QuantEcon recipe.
- `v2.3/project/simulations/frontier_figure.py` — the Figure 1 generator.
- `v2.3/requirements.txt`, `v2.3/BUILD_INFO.json`, `v2.3/MANIFEST.sha256` —
  environment and package metadata.
- `v2.3/README.pdf` and PDF companions for every Markdown document.

`v2.3/` is the anonymised review copy of the replication package (author
details are in this root README and in `v2.3/project/CITATION.cff`). To check
file integrity:

```bash
cd v2.3
sha256sum -c MANIFEST.sha256
```

The recorded Lean logs report 0 errors, 0 `sorry`, and only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The Lean check covers the
finite-state algebra under the stated assumptions; the insurance cross-partial,
the credit accounting, and the policy comparison are paper-level results
checked symbolically and numerically. The Lean build depends on the pinned
EconLean workspace Mathlib path, so an external reader cannot rebuild it from
this repository alone without that checkout.

## Frozen v1 formalization (`projects/` and root files)

The top-level `projects/` directory, `MATHLIB-PIN.md`, and the original root
files are the frozen v1 Lean formalization from the earlier case-study
manuscript *What Formalization and Internal Review Changed: A Case Study in
Subsistence-Risk Adoption*. They are kept for provenance and are not imported
by the v2.3 model. The previous root README is preserved as
[`FROZEN-V1.md`](FROZEN-V1.md).

## Scope and limitations

- The repository is public and has no DOI.
- The numerical illustration is an ex-ante calibrated policy scenario, not a
  structural estimate; see the manuscript and its Supplementary Appendix C.
- The frozen v1 formalization documents the earlier methodology case study and
  does not represent the current manuscript.

## Citation and license

Citation metadata: `v2.3/project/CITATION.cff` (current release) and
`projects/AIClimateFoodSecurity/CITATION.cff` (frozen v1). The code is released
under the Apache License 2.0; see [`LICENSE`](LICENSE).

## Contact

Taotao Tu — `tutaotao_hust@126.com` — ORCID
[0000-0002-7328-0424](https://orcid.org/0000-0002-7328-0424).
