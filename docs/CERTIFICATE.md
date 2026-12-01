# Kernel Certificate Status

**GitHub repository**: https://github.com/BenFrohman/four-frontiers-boundary-markers

**DOI**: [10.5281/zenodo.24546175](https://doi.org/10.5281/zenodo.24546175)

**ORCID**: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)

## Current status

The official kernel certificate is the `kernel-certificate` artifact uploaded by the Kernel certificate workflow (`.github/workflows/kernel-certificate.yml`) for the exact commit. Only that CI artifact counts as a certificate; this file does not record a hand-written manifest hash or axiom list.

## Statements as recorded in the Lean modules

- `card_E_F7`: `#E(𝔽_7) = 10` and `card_E_F13`: `#E(𝔽_13) = 19` for y² = x³ - x² - 12 (projective, including 𝒪), in `Fourfrontiers/TorsionPointCounts.lean`.
- `count_F7` / `count_F13`: the same counts, in `Fourfrontiers/TorsionReduction.lean`, where `affineCount` counts affine points (x, y).
- `cert_below_100`: among primes p < 100, P2 fails exactly at p = 17 and p = 89 and holds for every other such prime; P3 holds for every prime p < 100, in `Fourfrontiers/BoundedPrimeCertificate.lean`.
- `torsion_trivial` is a named hypothesis (`E(ℚ)_tors = {O}` for the same curve). It is not discharged: Mathlib has no Nagell–Lutz theorem. `P0_infinite_order` is conditional on that hypothesis, in `Fourfrontiers/Curve3936b1TrivialTorsion.lean`.

## Certified markers that are present

- Sextic Jacobian numbers
- Incidence dimension arithmetic
- Height growth bound (in `HeightDuplication.lean`)

Copyright (c) 2026 Benjamin Stanley Frohman. Apache License 2.0.
