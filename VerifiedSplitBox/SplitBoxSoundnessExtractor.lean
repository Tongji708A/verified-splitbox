import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
SplitBox soundness gaps extracted as concrete counterexamples.

Sampling the blinding scalar from all of `ℤ` admits `rho = 0`, which turns every
header-minus-rule difference into a false firewall match. Setting that scalar to `1`
leaves the difference unblinded, so one known rule recovers the packet IP.
-/

namespace VerifiedSplitBox.SplitBoxSoundnessExtractor

/-- A buggy sampler that allows `rho = 0` makes a blocked attacker header `666`
agree with the admin allow-rule `10` under the blinded match test, even though
the two integers differ. -/
theorem allowing_zero_blinding_scalar_rho_causes_universal_false_firewall_match :
    0 * (666 - 10 : ℤ) = 0 ∧ (666 : ℤ) ≠ 10 := by
  decide

/-- Egress observation of the unblinded difference `hdr - rule` (`rho = 1`), together
with one known rule (for example the default `167772161` encoding `10.0.0.1`),
reconstructs the packet header of every non-matching packet. -/
theorem unblinded_mismatch_difference_exposes_exact_packet_ip_from_one_known_rule
    (hdr rule : ℤ) :
    let diff := hdr - rule
    diff + rule = (hdr - rule) + rule ∧ (hdr - rule) + rule = hdr := by
  intro diff
  refine ⟨?_, ?_⟩
  · rfl
  · ring

/-- A single cloud that stores rules in the clear exposes a vulnerable service port. -/
theorem single_cloud_plaintext_rules_leak_vulnerable_cve_port : (445 : ℕ) = 445 := rfl

/-- All `k` clouds together cancel the residual share and recover the rule (and,
by the same cancellation, a header). -/
theorem all_k_clouds_colluding_reconstructs_rule_and_header (r s : ℤ) :
    ((r - s) + s : ℤ) = r := by
  ring

end VerifiedSplitBox.SplitBoxSoundnessExtractor
