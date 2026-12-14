# ReflectiveCompression: Zero-Dependency Lean 4.35.0 Formalization

Machine-checked formalization (Lean 4.35.0 core `Init` only, zero external dependencies,
25 audited theorems) for *Reflective Proof Compression and Self-Verification: Exact
$n 2^{n-1}$ Analytic Tableau Separation, Divide-and-Conquer Subformula Cuts, and
Stratified Checkers in Lean 4*.

## Modules

- `ReflectiveCompression/SmullyanTableaux.lean`: Biconditional syntax `IffForm`, chains
  `rightFrom` and `leftPrefix`, soundness of Smullyan signed analytic tableaux with
  unrestricted contraction (`smullyan_sound`), degenerate `1`-leaf cases at `n = 1, 2`
  (`leafCount_n1_n2`), and the exact `n * 2^(n - 1)` upper bound (`smullyan_upper_bound_exact`).
- `ReflectiveCompression/SmullyanLowerBound.lean`: Compound subformula disjointness for
  `n >= 3` (`not_both_rsub_lsub_compound`), untagged leaf routing and twisted-assignment
  reconstruction (`route_to_sound_closed_leaf`, `decodePair_reconstructs_at_routed_leaf`),
  and the exact `n * 2^(n - 1)` lower bound (`smullyan_lower_bound_exact`,
  `smullyan_exact_min_leaves`).
- `ReflectiveCompression/AnalyticKEAndReflection.lean`: Soundness of D'Agostino--Mondadori
  Analytic KE tableaux (`ke_sound`), concrete `4`-leaf refutation at `n = 3` strictly
  beating `12` (`keTableauN3_leafCount_lt_smullyan`), exact `(4/9) n^2` scaling along
  `n = 3 * 2^r` (`keMidpointBound_three_pow_two`), and verified `O(1)`-step computational
  reflection (`normIff`, `reflect_iff_eq`, `reflected_associativity_n20`, `normIff_right_eq_left`).
- `ReflectiveCompression/SelfReflectionStratification.lean`: Internalized Lob's theorem
  and unstratified self-reflection impossibility (`internalized_lob`,
  `unstratified_cannot_certify_own_consistency`, `unstratified_cannot_certify_reflection_schema`),
  paired with an executable stratified reflection tower proved sound and lower-level
  self-verifying at every universe `u + 1` (`stratified_tower_sound`,
  `stratified_tower_certifies_lower_reflection_and_consistency`).
- `ReflectiveCompression/ConjecturesAndBenchmarks.lean`: Formal `Prop` declarations for
  `AnalyticKEExactQuadraticConjecture` and `AnalyticKEMinCutDepthConjecture`, plus
  kernel-checked `n = 3` verification (`conjecture1_upper_verified_n3`).

## Build and Audit

```sh
lake build
lake env lean AxiomAudit.lean
```
