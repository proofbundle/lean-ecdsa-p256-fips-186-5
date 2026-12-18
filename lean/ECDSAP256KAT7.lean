-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from hashed sources (see ground-truths/ECDSAP256KAT.provenance.json); do not edit.
import ECDSAP256
import ECDSAP256Vectors

namespace ECDSAP256.KAT
open ECDSAP256 ECDSAP256.Vectors

/-! ## Public-key derivation `Q = x·G` (RFC 6979 A.2.5 key pair, ACVP group key) -/
theorem pub_rfc : scalarMul x_rfc G = U_rfc := by decide +kernel
theorem pub_acvp : scalarMul d_acvp G = Q_acvp := by decide +kernel
/-- The same key with the affine reference ladder (one inversion per step). -/
theorem pub_rfc_aff : scalarMulAff x_rfc G = U_rfc := by decide +kernel

end ECDSAP256.KAT
