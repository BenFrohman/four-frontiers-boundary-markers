# four-frontiers-boundary-markers

[![Kernel certificate](https://github.com/BenFrohman/four-frontiers-boundary-markers/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/four-frontiers-boundary-markers/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/four-frontiers-boundary-markers/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/four-frontiers-boundary-markers/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24546175.svg)](https://doi.org/10.5281/zenodo.24546175)

Lean 4 formalization of machine-checkable boundary markers for four research frontiers: sextic Jacobian Hodge numbers, quintic mirror instantons, incidence dimension for Clemens, and height bounds for the curve 3936b1.

These Lean modules record boundary markers: the Birational Tail Condition (Clemens, $d \ge 12$) remains an open interface. The statement $E(\mathbb{Q})_{\mathrm{tors}} = \{O\}$ for the curve 3936b1 ($y^2 = x^3 - x^2 - 12$) is an explicitly named hypothesis (`Fourfrontiers.Curve3936b1.torsion_trivial`), labeled conditional: Mathlib has no Nagell–Lutz theorem, so the kernel does not discharge it. Under that hypothesis, $P_0 = (4, 6)$ has infinite order. See `docs/STATUS.md` and `FrontiersArchitecture.lean`.

Kernel-checked point counts on $y^2 = x^3 - x^2 - 12$: $\#E(\mathbb{F}_7) = 10$ and $\#E(\mathbb{F}_{13}) = 19$ (projective, including $\mathcal{O}$). Among primes $p < 100$, the predicate $P_2$ (that $p^3-p^2-12$ is not of the form $r^2 s$ for distinct primes $r,s$) fails exactly at $p = 17$ and $p = 89$, and holds for every other such prime; $P_3$ holds for every prime $p < 100`.

**CI note (Nov 30, 2026):** the earlier `lean.yml` ran `lake build || true`, so its green badge did not mean the build passed. It is kept in `historical/workflows/lean.yml`. Only the Kernel certificate badge above reflects a real build.

Modules: `FrontiersArchitecture.lean`, `Fourfrontiers.lean`, and every file under `Fourfrontiers/` (all built by `lake build`).

## Zenodo

- *A Machine-Checked Frontier Reduction and Cohomological Rigidity Equivalence for Clemens' Conjecture*: [10.5281/zenodo.24546175](https://doi.org/10.5281/zenodo.24546175)
- *Machine-Checkable Boundary Markers and Lean Formalizations of Period Conjectures*: [10.5281/zenodo.24575815](https://doi.org/10.5281/zenodo.24575815) (shared with [grothendieck-period-conjectures](https://github.com/BenFrohman/grothendieck-period-conjectures))

## How to reproduce

One command, from a clone (needs [elan](https://github.com/leanprover/elan); it installs `leanprover/lean4:v4.22.0` from `lean-toolchain`):

```bash
lake exe cache get && lake build
```

The dependency lock file is `lake-manifest.json`. It was produced by Lake itself in the **Lake manifest** CI workflow, not written by hand.

## What CI checks

- **Kernel certificate** (`.github/workflows/kernel-certificate.yml`): installs the pinned toolchain with elan, records the toolchain and the sha256 of `lake-manifest.json`, runs `lake build`, scans every tracked `.lean` file and the full build log for `sorry`/`admit`/`native_decide`/`axiom` (no skip lists), runs `#print axioms` (`collectAxioms`) on every theorem, and replays every module through Lean's external kernel checker. The raw logs are uploaded as the `kernel-certificate` artifact of each run. Only that official CI artifact counts as a certificate.
- **Lean header** (`.github/workflows/lean-header.yml`): every Lean file starts with the copyright block (`scripts/lean_header.py --check .`).
- **Lake manifest** (`.github/workflows/lake-manifest.yml`): regenerates the lock file with `lake update` when the lakefile or toolchain changes.

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

## Paper and Certificate

- **Full Paper (LaTeX + Lean 4):** [paper/four-frontiers-boundary-markers-paper.pdf](paper/four-frontiers-boundary-markers-paper.pdf)
- **Pure Lean 4 Source & CI Certificate:** [paper/four-frontiers-boundary-markers-lean-certificate.pdf](paper/four-frontiers-boundary-markers-lean-certificate.pdf)
- **Signed Manifest:** [paper/SHA256SUMS](paper/SHA256SUMS) and [paper/SHA256SUMS.sig](paper/SHA256SUMS.sig) (see [paper/VERIFY_SIGNATURE.md](paper/VERIFY_SIGNATURE.md))
- **Zenodo Paper DOI:** Pending Zenodo Depositor publication.
- **License:** Paper licensed under CC BY 4.0 (© 2027 Benjamin Stanley Frohman); code licensed under Apache-2.0. Grok AI helped with scaffolding, not as a co-author.
