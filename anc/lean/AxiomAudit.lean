import ReflectiveCompression

/-!
  Run `lake env lean AxiomAudit.lean`.
  Every theorem below must report either `does not depend on any axioms` or a subset of
  Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

open ReflectiveCompression

-- Tier 1: Exact n * 2^(n - 1) Cut-Free Smullyan Analytic Tableau Upper and Lower Bounds
#print axioms eval_rightFrom_eq_leftPrefix
#print axioms smullyan_sound
#print axioms leafCount_n1_n2
#print axioms smullyan_upper_bound_exact
#print axioms not_both_rsub_lsub_compound
#print axioms route_to_sound_closed_leaf
#print axioms decodePair_reconstructs_at_routed_leaf
#print axioms nodup_subset_length_le
#print axioms smullyan_lower_bound_exact
#print axioms smullyan_exact_min_leaves

-- Tier 2: D'Agostino-Mondadori Analytic KE Tableaux and Quadratic (4/9) n^2 Scaling
#print axioms ke_sound
#print axioms keTableauN3_leafCount_lt_smullyan
#print axioms keMidpointBound_three_pow_two

-- Tier 3: Certified O(1)-Step Computational Reflection Kernel (`normIff`)
#print axioms evalXorList_symDiff
#print axioms normIff_denote
#print axioms reflect_iff_eq
#print axioms reflected_associativity_n20
#print axioms normIff_right_eq_left

-- Self-Reflection Stratification Dichotomy (Unstratified Impossibility vs. Stratified Tower)
#print axioms internalized_lob
#print axioms unstratified_cannot_certify_own_consistency
#print axioms sound_unstratified_cannot_certify_own_consistency
#print axioms unstratified_cannot_certify_reflection_schema
#print axioms stratified_tower_sound
#print axioms stratified_tower_certifies_lower_reflection_and_consistency

-- Conjecture benchmark verification at n = 3
#print axioms conjecture1_upper_verified_n3
