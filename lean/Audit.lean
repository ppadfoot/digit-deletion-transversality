import DigitDeletion

/-!
Axiom audit: run `lake env lean Audit.lean`.  Every line must list only
`propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`).
-/

open DigitDeletion

-- Section 1: ℤ_R and digit deletion
#print axioms pow_mul_eq_zero
#print axioms exists_pow_mul
#print axioms res_Dn_of_eq
#print axioms Dn_natCast
#print axioms res_Dn_add
#print axioms Dn_iterate
#print axioms res_one_Dn
#print axioms resHom_Dn_mul
#print axioms entropy_exists
#print axioms v_ncard_inter_le
#print axioms pre_affine_ncard
-- Section 2
#print axioms pow_slot
#print axioms slot_disjoint
#print axioms slot_end_bounds
#print axioms string_value_modEq
#print axioms strings_realize
#print axioms next_word_tail
#print axioms next_stage_targets
#print axioms growth
#print axioms growth_log
#print axioms width_ge
-- Section 3
#print axioms dims_excess_deficit
#print axioms coprime_case
#print axioms base_six
#print axioms inactive_piece
#print axioms inactive_blocks_card
#print axioms block_add
-- Section 4
#print axioms U_add_V_lt
#print axioms block_sum_lt
#print axioms y_dim
#print axioms sum_dim_lt_one
#print axioms sum_dim_le
#print axioms card_class_lt
#print axioms crt_unique
-- Sections 5–7
#print axioms small_atoms
#print axioms ratio_ineq
#print axioms bayes
#print axioms kl_conditioning
#print axioms walk_signed_sum
#print axioms walk_signed_sum_bound
#print axioms fiber_card
#print axioms circle_signed_sum
#print axioms crt_convolution
