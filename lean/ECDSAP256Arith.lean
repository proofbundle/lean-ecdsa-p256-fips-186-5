-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Postulate-free arithmetic for the ECDSA P-256 development

Core's `Nat.div_eq`, `Nat.mod_eq`, `Nat.add_mod`, `Nat.mul_mod`, `Nat.sub_add_cancel`,
`List.length_append`, ... carry a logical postulate (they are proved with automation tactics).
Everything needed here is re-proved by induction from the fuel-based definitions of
`Nat.div`/`Nat.mod`, using only core lemmas whose postulate census is empty.
-/
set_option linter.deprecated false

namespace ECDSAP256.Arith

/-! ## Subtraction -/
theorem sub_add_cancel' : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b := by
  intro a; induction a with
  | zero => intro b _; rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

theorem add_sub_cancel_left' : ∀ (a b : Nat), (a + b) - a = b := by
  intro a; induction a with
  | zero => intro b; rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => intro b; rw [Nat.succ_add, Nat.succ_sub_succ, ih]

theorem add_sub_cancel_right' (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm]; exact add_sub_cancel_left' b a

/-! ## Division: postulate-free unfolding from the fuel-based definition -/
theorem div_go_succ (y : Nat) (hy : 0 < y) (f x : Nat) (h : x < f + 1) :
    Nat.div.go y hy (f + 1) x h =
      if hyx : y ≤ x then Nat.div.go y hy f (x - y) (Nat.div_rec_fuel_lemma hy hyx h) + 1 else 0 := rfl

theorem div_go_fuel (y : Nat) (hy : 0 < y) : ∀ (f1 f2 x : Nat) (h1 : x < f1) (h2 : x < f2),
    Nat.div.go y hy f1 x h1 = Nat.div.go y hy f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1; exact absurd h1 (Nat.not_lt_zero x)
  | succ f ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_lt_zero x)
    | succ f2 =>
      rw [div_go_succ, div_go_succ]
      cases Nat.decLe y x with
      | isTrue hyx => rw [dif_pos hyx, dif_pos hyx, ih f2 (x - y) _ _]
      | isFalse hyx => rw [dif_neg hyx, dif_neg hyx]

unseal Nat.div in
theorem div_unfold (x y : Nat) :
    x / y = if hy : 0 < y then Nat.div.go y hy (x + 1) x (Nat.lt_succ_self x) else 0 := rfl

theorem div_of_lt {x y : Nat} (h : x < y) : x / y = 0 := by
  rw [div_unfold]
  cases Nat.decLt 0 y with
  | isTrue hy => rw [dif_pos hy, div_go_succ, dif_neg (Nat.not_le_of_gt h)]
  | isFalse hy => rw [dif_neg hy]

theorem div_zero' (x : Nat) : x / 0 = 0 := by
  rw [div_unfold, dif_neg (Nat.lt_irrefl 0)]

theorem div_of_le {x y : Nat} (hy : 0 < y) (h : y ≤ x) : x / y = (x - y) / y + 1 := by
  rw [div_unfold, div_unfold, dif_pos hy, dif_pos hy, div_go_succ, dif_pos h]
  rw [div_go_fuel y hy x (x - y + 1) (x - y)]

/-! ## Modulus -/
unseal Nat.modCore in
theorem modCore_unfold (x y : Nat) :
    Nat.modCore x y = if hy : 0 < y then Nat.modCore.go y hy (x + 1) x (Nat.lt_succ_self x) else x := rfl

theorem mod_go_succ (y : Nat) (hy : 0 < y) (f x : Nat) (h : x < f + 1) :
    Nat.modCore.go y hy (f + 1) x h =
      if hyx : y ≤ x then Nat.modCore.go y hy f (x - y) (Nat.div_rec_fuel_lemma hy hyx h) else x := rfl

theorem mod_go_fuel (y : Nat) (hy : 0 < y) : ∀ (f1 f2 x : Nat) (h1 : x < f1) (h2 : x < f2),
    Nat.modCore.go y hy f1 x h1 = Nat.modCore.go y hy f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1; exact absurd h1 (Nat.not_lt_zero x)
  | succ f ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_lt_zero x)
    | succ f2 =>
      rw [mod_go_succ, mod_go_succ]
      cases Nat.decLe y x with
      | isTrue hyx => rw [dif_pos hyx, dif_pos hyx, ih f2 (x - y) _ _]
      | isFalse hyx => rw [dif_neg hyx, dif_neg hyx]

theorem mod_succ_unfold (n m : Nat) :
    (n + 1) % m = if m ≤ n + 1 then Nat.modCore (n + 1) m else n + 1 := rfl

theorem mod_of_lt {x y : Nat} (h : x < y) : x % y = x := by
  cases x with
  | zero => rfl
  | succ n => rw [mod_succ_unfold, if_neg (Nat.not_le_of_gt h)]

theorem mod_go_eq_mod (y : Nat) (hy : 0 < y) :
    ∀ (f z : Nat) (hz : z < f), Nat.modCore.go y hy f z hz = z % y := by
  intro f z hz
  cases f with
  | zero => exact absurd hz (Nat.not_lt_zero z)
  | succ f =>
    cases z with
    | zero => rw [mod_go_succ, dif_neg (Nat.not_le_of_gt hy)]; rfl
    | succ k =>
      rw [mod_go_succ, mod_succ_unfold]
      cases Nat.decLe y (k + 1) with
      | isTrue hyk =>
        rw [dif_pos hyk, if_pos hyk, modCore_unfold, dif_pos hy, mod_go_succ, dif_pos hyk]
        exact mod_go_fuel y hy f (k + 1) (k + 1 - y) _ _
      | isFalse hyk => rw [dif_neg hyk, if_neg hyk]

theorem mod_of_le {x y : Nat} (hy : 0 < y) (h : y ≤ x) : x % y = (x - y) % y := by
  cases x with
  | zero => exact absurd (Nat.lt_of_lt_of_le hy h) (Nat.lt_irrefl 0)
  | succ n =>
    rw [mod_succ_unfold, if_pos h, modCore_unfold, dif_pos hy, mod_go_succ, dif_pos h]
    exact mod_go_eq_mod y hy (n + 1) (n + 1 - y) _

theorem mod_zero' (x : Nat) : x % 0 = x := by
  cases x with
  | zero => rfl
  | succ n => rw [mod_succ_unfold, if_pos (Nat.zero_le _), modCore_unfold, dif_neg (Nat.lt_irrefl 0)]

/-- `y * (x / y) + x % y = x`, by the (postulate-free) recursion principle of division. -/
theorem div_add_mod' (x y : Nat) : y * (x / y) + x % y = x := by
  induction x, y using Nat.div.inductionOn with
  | ind x y h ih =>
    rw [div_of_le h.1 h.2, mod_of_le h.1 h.2, Nat.mul_succ, Nat.add_right_comm, ih, Nat.add_comm]
    exact sub_add_cancel' h.2
  | base x y h =>
    cases Nat.decLt 0 y with
    | isTrue hy =>
      have hxy : x < y := Nat.lt_of_not_le (fun hle => h ⟨hy, hle⟩)
      rw [div_of_lt hxy, mod_of_lt hxy, Nat.mul_zero, Nat.zero_add]
    | isFalse hy =>
      have : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hy)
      rw [this, div_zero', mod_zero', Nat.mul_zero, Nat.zero_add]

theorem mod_add_div' (x y : Nat) : x % y + y * (x / y) = x := by
  rw [Nat.add_comm]; exact div_add_mod' x y

/-- `(y * q + r) % y = r % y` -/
theorem mul_add_mod' (y : Nat) : ∀ (q r : Nat), (y * q + r) % y = r % y := by
  intro q
  induction q with
  | zero => intro r; rw [Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
    intro r
    cases Nat.decLt 0 y with
    | isTrue hy =>
      have hle : y ≤ y * (q + 1) + r := by
        rw [Nat.mul_succ]
        exact Nat.le_trans (Nat.le_add_left y (y * q)) (Nat.le_add_right _ r)
      rw [mod_of_le hy hle, Nat.mul_succ, Nat.add_right_comm, add_sub_cancel_right', ih]
    | isFalse hy =>
      have : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hy)
      rw [this, Nat.zero_mul, Nat.zero_add]

theorem add_mod_left' (a b y : Nat) : (a + b) % y = (a % y + b) % y := by
  have h1 := mod_add_div' a y
  have : a + b = y * (a / y) + (a % y + b) := by
    rw [← Nat.add_assoc, Nat.add_comm (y * (a / y)), h1]
  rw [this, mul_add_mod']

theorem add_mod_right' (a b y : Nat) : (a + b) % y = (a + b % y) % y := by
  rw [Nat.add_comm a b, add_mod_left', Nat.add_comm]

theorem add_mod' (a b y : Nat) : (a + b) % y = (a % y + b % y) % y := by
  rw [add_mod_left', add_mod_right']

theorem mod_mod' (a y : Nat) : a % y % y = a % y := by
  have := add_mod_left' a 0 y
  rw [Nat.add_zero, Nat.add_zero] at this
  exact this.symm

theorem mod_eq_zero_of_mul (y q : Nat) : (y * q) % y = 0 := by
  have := mul_add_mod' y q 0
  rw [Nat.add_zero] at this
  rw [this]
  cases y with
  | zero => rfl
  | succ y => exact mod_of_lt (Nat.zero_lt_succ y)

/-! ## Lists -/
theorem length_append' {α : Type} : ∀ (l1 l2 : List α), (l1 ++ l2).length = l1.length + l2.length := by
  intro l1 l2
  induction l1 with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih => rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.succ_add]

theorem append_assoc' {α : Type} : ∀ (l1 l2 l3 : List α), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3) := by
  intro l1 l2 l3
  induction l1 with
  | nil => rw [List.nil_append, List.nil_append]
  | cons x xs ih => rw [List.cons_append, List.cons_append, List.cons_append, ih]

theorem append_nil' {α : Type} : ∀ (l : List α), l ++ [] = l := by
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, ih]

theorem length_reverseAux' {α : Type} : ∀ (l acc : List α), (List.reverseAux l acc).length = l.length + acc.length := by
  intro l
  induction l with
  | nil => intro acc; rw [List.reverseAux, List.length_nil, Nat.zero_add]
  | cons x xs ih => intro acc; rw [List.reverseAux, ih, List.length_cons, List.length_cons, Nat.add_succ, Nat.succ_add]

theorem length_reverse' {α : Type} (l : List α) : l.reverse.length = l.length := by
  rw [List.reverse, length_reverseAux', List.length_nil, Nat.add_zero]

theorem and_eq_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact absurd h (by intro h'; cases h')
  | true => cases b with
    | false => exact absurd h (by intro h'; cases h')
    | true => exact ⟨rfl, rfl⟩

end ECDSAP256.Arith
