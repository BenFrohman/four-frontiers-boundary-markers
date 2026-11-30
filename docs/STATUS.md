# Status of four-frontiers-boundary-markers

## Certified markers (proved)
- Sextic Jacobian: h^{2,2}_prim = 1751, b_4 = 2606
- Incidence dimension arithmetic and 5-way rigidity equivalence (under the stated geometric hypotheses)
- Frontier reduction for Clemens Conjecture
- Height growth bound for curve 3936b1
- Point counts on y² = x³ - x² - 12: #E(𝔽_7) = 10 and #E(𝔽_13) = 19 (projective, including 𝒪). These are `card_E_F7`, `card_E_F13`, `count_F7`, and `count_F13`, with `affineCount` counting affine points (x, y).
- Among primes p < 100, P2 (p³ − p² − 12 is not of the form r²s for distinct primes r, s) fails exactly at p = 17 and p = 89, and holds for every other such prime; P3 holds for every prime p < 100 (`cert_below_100`).

## Conditional (named hypothesis, not discharged)
- E(ℚ)_tors = {O} for y² = x³ - x² - 12 is the named hypothesis `Fourfrontiers.Curve3936b1.torsion_trivial` (Mathlib has no Nagell–Lutz theorem). Under that hypothesis, P0 = (4, 6) has infinite order (`P0_infinite_order`).

## Open interfaces
- H2 asymptotic (p ≥ 10^6)
- H3 inert primes (p ≡ 3 mod 4)
- Hodge for unspecified smooth sextic fourfold
- Clemens open tail (singular d=12 and d ≥ 13)

## Flagged, unchanged
The following theorems are inhabited by `trivial` and prove only `True`. They were left unchanged so they can be reviewed rather than silently rewritten:
- `formal_group_congruence_open` in `Fourfrontiers/FormalGroupCongruence.lean`
- `torsion_trivial_under_injectivity` in `Fourfrontiers/TorsionReduction.lean`

Copyright (c) 2026 Benjamin Stanley Frohman. Apache License 2.0.
