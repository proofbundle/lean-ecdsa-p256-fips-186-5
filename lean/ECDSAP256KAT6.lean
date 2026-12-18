-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors
import ECDSAP256KAT4
import ECDSAP256KAT5

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "test": step h (one iteration accepted), nonce, signature, verification -/
theorem genLoop_test : genLoop 64 K2_test V2_test = k_test := by decide +kernel
/-- `rfc6979K x_rfc msg_test = k` by chaining the checkpoints (no recomputation). -/
theorem rfc6979K_test : rfc6979K x_rfc msg_test = k_test := by
  unfold rfc6979K generateK
  rw [sha_test, drbgK2_test, drbgV2_test]
  exact genLoop_test
theorem signK_test : ecdsaSignK x_rfc k_test msg_test = ⟨r_test, s_test⟩ := by decide +kernel
theorem sign_test : ecdsaSign x_rfc msg_test = ⟨r_test, s_test⟩ := by
  unfold ecdsaSign
  rw [rfc6979K_test]
  exact signK_test
theorem verify_test : ecdsaVerify U_rfc msg_test ⟨r_test, s_test⟩ = true := by decide +kernel

end ECDSAP256.KAT
