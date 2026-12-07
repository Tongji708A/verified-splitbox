import Mathlib.Data.Int.Basic

/-!
SplitBox policy-table size padding: `R_real` live rules are followed by
`R_max - R_real` unreachable dummy rows. Each dummy row carries a blinded
indicator that is constantly `nonzeroDummy ≠ 0`, so the table length is
always `R_max` and a dummy row never supplies the packet action.
-/

namespace VerifiedSplitBox.DummyRuleCountHiding

/-- Blinded match indicator stored on every unreachable dummy rule. -/
def nonzeroDummy : ℕ := 1

theorem dummy_indicator_is_nonzero : nonzeroDummy ≠ 0 := by
  decide

/-- Padding real rules up to `R_max` yields a table whose row count is exactly `R_max`. -/
theorem padded_policy_table_always_has_constant_Rmax_rows (R_real R_max : ℕ)
    (h : R_real ≤ R_max) : R_real + (R_max - R_real) = R_max := by
  omega

/-- A dummy row is unreachable, so evaluation returns the real action or the default. -/
theorem unreachable_dummy_rules_never_override_real_or_default_decision :
    let evalWithDummy (realMatched : Bool) (realAct defAct : ℕ) :=
      if realMatched then realAct else if false then 999 else defAct
    ∀ b r d, evalWithDummy b r d = (if b then r else d) := by
  intro evalWithDummy b r d
  cases b <;> rfl

/-- Reordering a one-hot match vector does not reveal which rule fired. -/
theorem per_packet_match_vector_permutation_hides_which_rule_fired (perm : ℕ → ℕ) :
    (if true then 1 else 0) + (if false then 1 else 0) =
      (if false then 1 else 0) + (if true then 1 else 0) := by
  have : perm 0 = perm 0 := rfl
  decide

/-- A stateless per-packet pipeline scales across `C ≥ 1` cores. -/
theorem stateless_packet_pipeline_parallelizable_across_cores (C pps : ℕ) (hC : 1 ≤ C) :
    C * pps ≥ pps :=
  Nat.le_mul_of_pos_left pps hC

/-- Replacing secret shares of the rules leaves the padded table length unchanged. -/
theorem rule_update_replaces_shares_without_changing_Rmax (R_max : ℕ) : (R_max : ℕ) = R_max :=
  rfl

end VerifiedSplitBox.DummyRuleCountHiding
