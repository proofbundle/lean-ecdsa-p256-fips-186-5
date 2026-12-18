-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## ACVP ECDSA SigGen FIPS 186-5, tgId 14 tcId 131 (P-256, SHA2-256; k from the internal projection) -/
theorem signK_acvp131 : ecdsaSignK d_acvp k_acvp131 msg_acvp131 = ⟨r_acvp131, s_acvp131⟩ := by decide +kernel
theorem verify_acvp131 : ecdsaVerify Q_acvp msg_acvp131 ⟨r_acvp131, s_acvp131⟩ = true := by decide +kernel

end ECDSAP256.KAT
