# AIClimateFoodSecurity — replication package

Replication package for the manuscript:

> **The Tail Trade-Off: Climate-Smart Technology, Catastrophic Risk, and
> Smallholder Food Security**
>
> Taotao Tu, College of Economics and Management and Laboratory for Intelligent
> Food Security Governance, Huazhong Agricultural University.

This repository hosts the minimal replication package for the paper's formal
and numerical claims. It contains only the files needed to inspect, rebuild,
or rerun the core results; the manuscript body, the submission package,
Supplementary Appendices A–C (shipped separately with the submission), the
earlier v1 artifacts, panel reports, and revision plans are excluded. Start at
`v2.3/README.md`.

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

Tag/release: `v2.3` (2026-12-26). The repository is private during
review and will be made public upon acceptance.

To check file integrity:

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

## Scope and limitations

- The repository has no DOI.
- The numerical illustration is an ex-ante calibrated policy scenario, not a
  structural estimate; see the manuscript and its Supplementary Appendix C.

## Citation and license

Citation metadata: `v2.3/project/CITATION.cff`. The code is released under the
Apache License 2.0; see `LICENSE`.

## Contact

Taotao Tu — `tutaotao_hust@126.com` — ORCID
[0000-0002-7328-0424](https://orcid.org/0000-0002-7328-0424).
