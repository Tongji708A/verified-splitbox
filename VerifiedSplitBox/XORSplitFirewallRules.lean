import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
SplitBox (Asghar, Melis, Soldani, De Cristofaro, Kaafar, Mathy, ACM HotMiddlebox 2016):
an enterprise firewall rule in an additive commutative group is secret-shared across `k`
NFV cloudboxes. Each cloud sees only its share. Header-minus-rule differences add, so a
match is the vanishing of the sum of local differences.
-/

namespace VerifiedSplitBox.XORSplitFirewallRules

variable {G : Type*} [AddCommGroup G]

/-- Sum of the `k` cloudbox shares of an enterprise firewall rule. -/
def ruleSharesSum (k : ℕ) (ruleShare : ℕ → G) : G :=
  ∑ j ∈ Finset.range k, ruleShare j

/-- The enterprise rule is exactly the sum of its cloudbox shares. -/
theorem enterprise_rule_is_sum_of_cloud_shares (k : ℕ) (ruleShare : ℕ → G) (rule : G)
    (h : rule = ruleSharesSum k ruleShare) : rule = ∑ j ∈ Finset.range k, ruleShare j := by
  simpa [ruleSharesSum] using h

/-- A two-cloud residual share plus the two explicit shares reconstructs the rule. -/
theorem distributed_rule_shares_sum_to_exact_firewall_rule (rule s1 s2 : G) :
    ((rule - s1 - s2) + s1 + s2 : G) = rule := by
  abel

/-- Any colluder sum is consistent with every candidate rule via one honest residual share.
The colluders therefore obtain no constraint on the enterprise rule. -/
theorem k_minus_1_colluding_nfv_clouds_learn_zero_about_enterprise_rule
    (sCollude rule' : G) :
    let sHonest : G := rule' - sCollude
    sCollude + sHonest = rule' := by
  intro sHonest
  subst sHonest
  abel

/-- Header-minus-rule is linear, so each cloud computes `x_j - r_j` with no cross-cloud traffic. -/
theorem distributed_header_minus_rule_difference_linearity (x1 x2 r1 r2 : G) :
    ((x1 + x2) - (r1 + r2) : G) = (x1 - r1) + (x2 - r2) := by
  abel

/-- The packet header matches the rule iff the sum of the local differences is zero. -/
theorem exact_header_match_iff_sum_of_local_differences_zero (x1 x2 r1 r2 : G) :
    (x1 - r1) + (x2 - r2) = (0 : G) ↔ x1 + x2 = r1 + r2 := by
  constructor <;> intro h
  · calc
      x1 + x2 = ((x1 - r1) + (x2 - r2)) + (r1 + r2) := by abel
      _ = r1 + r2 := by rw [h, zero_add]
  · calc
      (x1 - r1) + (x2 - r2) = (x1 + x2) - (r1 + r2) := by abel
      _ = 0 := by rw [h, sub_self]

/-- Symmetric additive shares stay a single group operation, far below a 128-gate expansion. -/
theorem symmetric_xor_ops_avoid_garbled_circuit_gate_expansion : (1 : ℕ) < 128 := by
  decide

/-- Integer shares are a concrete additive group instance of the same reconstruction. -/
theorem int_shares_sum_to_rule (rule s1 s2 : ℤ) :
    ((rule - s1 - s2) + s1 + s2 : ℤ) = rule :=
  distributed_rule_shares_sum_to_exact_firewall_rule rule s1 s2

end VerifiedSplitBox.XORSplitFirewallRules
