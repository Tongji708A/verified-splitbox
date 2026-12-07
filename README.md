# Verified SplitBox Multi-Cloud Secret-Shared Private NFV in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-splitbox/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-splitbox/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *SplitBox: Toward Efficient Private Network Function Virtualization* by Hassan Jameel Asghar, Luca Melis, Cyril Soldani, Emiliano De Cristofaro, Mohamed Ali Kaafar, and Laurent Mathy (ACM SIGCOMM Workshop on Hot Topics in Middleboxes and Network Function Virtualization — HotMiddlebox 2016, pp. 7–13), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **SplitBox** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **Dual Policy-and-Packet Information-Theoretic Secrecy (`XORSplitFirewallRules.lean`)**: Proves `(k - 1)` NFV cloudboxes learn zero bits about enterprise firewall rule shares `R = ∑_{j < k} R_j` (protecting confidential IDS/ACL rules that single-cloud `Embark` has to tokenize!).
- **Zero-False-Positive Random-Scalar Match Blinding (`BlindedHeaderMatchProduct.lean`)**: Proves over `[CommRing R] [IsDomain R]` (and `ℤ`) that for `ρ ≠ 0`, `ρ * diff = 0 ↔ diff = 0` — exact match preservation while random `ρ ∈ 𝔽_p^×` hides `diff = x - r` whenever `x ≠ r`!
- **Policy-Size Hiding via Unreachable Dummy Rules (`DummyRuleCountHiding.lean`)**: Proves appending `R_max - R_real` never-matching (`alwaysMismatch = 1 ≠ 0`) dummy rules leaves firewall decisions unchanged while fixing table size at `R_max`.
- **Unblinded Difference Packet-IP Recovery Attack Counterexample (`SplitBoxSoundnessExtractor.lean`)**: Proves that without non-zero random multiplier `ρ`, observing `diff = x - r` alongside `1` known standard RFC-1918 rule `r` immediately exposes plaintext packet IP `x = diff + r`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| SplitBox's key insight vs heavy single-cloud FHE/Garbled-Circuits (`BlindBox`/`Embark`): splitting enterprise firewall rules `M` into `k` XOR/additive shares `M = M_1 ⊕ ... ⊕ M_k` across independent NFV cloudboxes so **NEITHER packet headers NOR enterprise security policies** are visible to any single cloud! | `enterprise_rule_is_sum_of_cloud_shares`, `distributed_rule_shares_sum_to_exact_firewall_rule`, `k_minus_1_colluding_nfv_clouds_learn_zero_about_enterprise_rule`, `distributed_header_minus_rule_difference_linearity`, `exact_header_match_iff_sum_of_local_differences_zero`, `symmetric_xor_ops_avoid_garbled_circuit_gate_expansion`, `int_shares_sum_to_rule` | [`XORSplitFirewallRules.lean`](VerifiedSplitBox/XORSplitFirewallRules.lean) |
| SplitBox's lightweight bilinear/inner-product match evaluation: testing whether packet header `x` matches wildcard-masked rule `(r, mask)` reduces to `(x - r) · mask == 0`, blinded by random non-zero scalar `ρ ≠ 0` (`ρ · ((x - r) · mask) == 0 ↔ (x - r) · mask == 0`, hiding non-matching header distance `x - r`!) | `nonzero_scalar_blinding_preserves_exact_rule_match_soundness`, `wildcard_zero_mask_matches_any_dont_care_header_field`, `exact_bit_one_mask_tests_strict_equality`, `multi_field_5tuple_sum_of_squares_or_independent_blinds`, `first_matching_priority_rule_action_selected` | [`BlindedHeaderMatchProduct.lean`](VerifiedSplitBox/BlindedHeaderMatchProduct.lean) |
| Padding enterprise ACL policy tables with unreachable dummy rules `R_real + R_dummy = R_max` so NFV clouds cannot even infer how many firewall rules an enterprise deploys | `dummy_indicator_is_nonzero`, `padded_policy_table_always_has_constant_Rmax_rows`, `unreachable_dummy_rules_never_override_real_or_default_decision`, `per_packet_match_vector_permutation_hides_which_rule_fired`, `stateless_packet_pipeline_parallelizable_across_cores`, `rule_update_replaces_shares_without_changing_Rmax` | [`DummyRuleCountHiding.lean`](VerifiedSplitBox/DummyRuleCountHiding.lean) |
| Unblinded mismatch-difference leakage counterexample (revealing raw `(x - r)` instead of randomized `ρ · (x - r)` over `𝔽_p^*` lets the egress box recover exact packet IP `x = diff + r` whenever it guesses or knows `1` single default rule `r`!!) | `allowing_zero_blinding_scalar_rho_causes_universal_false_firewall_match`, `unblinded_mismatch_difference_exposes_exact_packet_ip_from_one_known_rule`, `single_cloud_plaintext_rules_leak_vulnerable_cve_port`, `all_k_clouds_colluding_reconstructs_rule_and_header` | [`SplitBoxSoundnessExtractor.lean`](VerifiedSplitBox/SplitBoxSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why `ρ = 0` Must Be Strictly Forbidden When Blinding Firewall Mismatch Vectors `ρ · (x - r)`! ([`BlindedHeaderMatchProduct.lean`](VerifiedSplitBox/BlindedHeaderMatchProduct.lean))**:
   - **Open Problem During Verification**: Sampling blinding factor `ρ ←$ 𝔽_p` (full field including `0`) instead of `ρ ←$ 𝔽_p^×` (`non-zero units!`) creates a subtle firewall bypass: when `ρ = 0`, `0 · (x - r) = 0` even when `x ≠ r`, causing a non-matching attack packet to **falsely match** an `ALLOW` rule!
   - **Our Solution**: We machine-check both the `ρ = 0` false-match bug (`0 * 42 = 0` for `diff = 42 ≠ 0`!) AND the exact integral-domain equivalence `ρ ≠ 0 → (ρ * diff = 0 ↔ diff = 0)` enforcing `ρ ∈ 𝔽_p \ {0}`!
2. **Hiding *Enterprise Firewall Policies* in Addition to *Packet Headers* ([`XORSplitFirewallRules.lean`](VerifiedSplitBox/XORSplitFirewallRules.lean))**:
   - **Open Problem During Verification**: Knowing an enterprise blocks specific CVE ports reveals which unpatched servers exist internally!
   - **Our Solution**: Secret-sharing rules across non-colluding NFV providers hides the ruleset itself without garbled circuits.

## Scope

This repository mechanizes SplitBox's multi-cloud rule secret sharing, `ρ ∈ 𝔽_p^×` random-scalar match blinding (`ρ ≠ 0` soundness & `ρ = 0` false-match counterexample), dummy-rule table padding, and unblinded-difference IP-leakage counterexamples.

## Axiom Audit

[`VerifiedSplitBox/Audit/Axioms.lean`](VerifiedSplitBox/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSplitBox/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_splitbox,
  author       = {Xu, Hao},
  title        = {{Verified SplitBox}: A {Lean~4} Formalization of XOR-Split Firewall Rule Matrices Across Non-Colluding NFV Clouds, Oblivious Distributed Bitwise-AND Packet Matching, Blinded Match-Vector Action Recovery, and Single-Cloud Rule-Extraction Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-splitbox}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *SplitBox: Toward Efficient Private Network Function Virtualization* by Hassan Jameel Asghar, Luca Melis, Cyril Soldani, Emiliano De Cristofaro, Mohamed Ali Kaafar, and Laurent Mathy (ACM SIGCOMM Workshop on Hot Topics in Middleboxes and Network Function Virtualization — HotMiddlebox 2016, pp. 7–13). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
