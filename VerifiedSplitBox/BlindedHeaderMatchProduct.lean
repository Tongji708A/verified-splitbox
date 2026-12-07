import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
SplitBox header match after a non-zero random scalar blind:

`blindedDiff := rho * ((hdr - rule) * wildcardMask)`.

Over an integral domain, multiplying by `rho ≠ 0` does not change whether the masked
header-minus-rule difference is zero.
-/

namespace VerifiedSplitBox.BlindedHeaderMatchProduct

/-- A non-zero blind preserves exact vanishing of the masked difference:
no false match and no missed match. -/
theorem nonzero_scalar_blinding_preserves_exact_rule_match_soundness
    {R : Type*} [CommRing R] [IsDomain R] (rho maskedDiff : R) (h_rho : rho ≠ 0) :
    rho * maskedDiff = 0 ↔ maskedDiff = 0 :=
  mul_eq_zero.trans (or_iff_right h_rho)

/-- A zero wildcard mask matches every header bit in that field. -/
theorem wildcard_zero_mask_matches_any_dont_care_header_field
    {R : Type*} [CommRing R] (rho hdr rule : R) :
    rho * ((hdr - rule) * (0 : R)) = 0 := by
  ring

/-- A one-mask on an exact field tests header equality after a non-zero blind. -/
theorem exact_bit_one_mask_tests_strict_equality
    {R : Type*} [CommRing R] [IsDomain R] (rho hdr rule : R) (h_rho : rho ≠ 0) :
    rho * ((hdr - rule) * (1 : R)) = 0 ↔ hdr = rule := by
  rw [mul_one, mul_eq_zero, or_iff_right h_rho, sub_eq_zero]

/-- Independent positive blinds on squared IP and port differences vanish together
iff both field differences are zero. -/
theorem multi_field_5tuple_sum_of_squares_or_independent_blinds
    (rho1 rho2 d_ip d_port : ℤ) (hp1 : rho1 > 0) (hp2 : rho2 > 0) :
    rho1 * (d_ip * d_ip) + rho2 * (d_port * d_port) = 0 ↔ (d_ip = 0 ∧ d_port = 0) := by
  constructor
  · intro h
    have hip : d_ip * d_ip ≥ 0 := mul_self_nonneg d_ip
    have hport : d_port * d_port ≥ 0 := mul_self_nonneg d_port
    have hnonneg1 : rho1 * (d_ip * d_ip) ≥ 0 := mul_nonneg (le_of_lt hp1) hip
    have hnonneg2 : rho2 * (d_port * d_port) ≥ 0 := mul_nonneg (le_of_lt hp2) hport
    have hle1 : rho1 * (d_ip * d_ip) ≤ 0 := by nlinarith
    have hle2 : rho2 * (d_port * d_port) ≤ 0 := by nlinarith
    have hz1 : rho1 * (d_ip * d_ip) = 0 := le_antisymm hle1 hnonneg1
    have hz2 : rho2 * (d_port * d_port) = 0 := le_antisymm hle2 hnonneg2
    have hip0 : d_ip * d_ip = 0 := by
      rcases mul_eq_zero.mp hz1 with hρ | hsq
      · exact absurd hρ (ne_of_gt hp1)
      · exact hsq
    have hport0 : d_port * d_port = 0 := by
      rcases mul_eq_zero.mp hz2 with hρ | hsq
      · exact absurd hρ (ne_of_gt hp2)
      · exact hsq
    exact ⟨mul_self_eq_zero.mp hip0, mul_self_eq_zero.mp hport0⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- The first matching rule wins: a hit on rule 1 selects action 1 even if rule 2 also hits. -/
theorem first_matching_priority_rule_action_selected :
    let decideAction (m1 m2 : Bool) (a1 a2 defAct : ℕ) :=
      if m1 then a1 else if m2 then a2 else defAct
    decideAction true true 1 0 0 = 1 :=
  rfl

end VerifiedSplitBox.BlindedHeaderMatchProduct
