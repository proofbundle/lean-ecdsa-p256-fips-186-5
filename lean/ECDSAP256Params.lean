-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Generated from the hashed NIST SP 800-186 text (see ground-truths/ECDSAP256Params.provenance.json); do not edit.
/-!
# NIST P-256 domain parameters (NIST SP 800-186 Section 3.2.1.3, February 2023)

Parsed from `pdftotext -layout` of NIST.SP.800-186.pdf (sha256 53c7cf3340528aaa0a7bbeaef947f2099568192367d4341a7d4abceb55f78432), subsection lines 752-806
(PDF pages 10-11); decimal and hexadecimal renderings agree for every parameter. Cofactor h = 1.
-/

namespace ECDSAP256.Params

/-- field prime p = 2^256 - 2^224 + 2^192 + 2^96 - 1 (SP 800-186 text line 758, page 21). -/
def p : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
/-- curve coefficient a = p - 3 (SP 800-186 text line 783, page 22). -/
def a : Nat := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
/-- curve coefficient b (SP 800-186 text line 788, page 22). -/
def b : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
/-- base point x-coordinate (SP 800-186 text line 792, page 22). -/
def Gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
/-- base point y-coordinate (SP 800-186 text line 796, page 22). -/
def Gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
/-- order of the base point (prime) (SP 800-186 text line 777, page 22). -/
def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
/-- cofactor h (SP 800-186 text line 776). -/
def h : Nat := 1

end ECDSAP256.Params
