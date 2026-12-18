-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors
import ECDSAP256KAT1
import ECDSAP256KAT2

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## RFC 6979 A.2.5 "sample": step h (one iteration accepted), nonce, signature, verification -/
theorem genLoop_sample : genLoop 64 K2_sample V2_sample = k_sample := by decide +kernel
/-- `rfc6979K x_rfc msg_sample = k` by chaining the checkpoints (no recomputation). -/
theorem rfc6979K_sample : rfc6979K x_rfc msg_sample = k_sample := by
  unfold rfc6979K generateK
  rw [sha_sample, drbgK2_sample, drbgV2_sample]
  exact genLoop_sample
theorem signK_sample : ecdsaSignK x_rfc k_sample msg_sample = ⟨r_sample, s_sample⟩ := by decide +kernel
theorem sign_sample : ecdsaSign x_rfc msg_sample = ⟨r_sample, s_sample⟩ := by
  unfold ecdsaSign
  rw [rfc6979K_sample]
  exact signK_sample
theorem verify_sample : ecdsaVerify U_rfc msg_sample ⟨r_sample, s_sample⟩ = true := by decide +kernel

end ECDSAP256.KAT
