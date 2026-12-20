prelude
import Init

namespace ArbitraryBiasCore1351

/-!
# Probe 1351: Clean-Room Lean 4.36.0 Core Certificate for `papers/arbitrary_bias/main.tex`

Zero-Mathlib, `Init`-only, zero-`sorry`, zero-custom-`axiom`, zero-`native_decide` formalization
of the algebraic, harmonic-analysis, order-theoretic, and combinatorial backbone of
*Random subsums have at most one exceptional bias* (`papers/arbitrary_bias/main.tex`):

1. **Lemma 2 (`amplify`)**: Symmetric submultiplicative weights, two-sided ratio bounds,
   exact commutator bound `|w(t+s) - w(t)| ≤ (w(s) - 1) * w(t)`, finite-support weighted
   convolution submultiplicativity, weighted commutator norm bound, disjoint-translate
   injectivity on `S₁ × [-η, η]` (with constructive existence of `η > 0` for any finite `S₁`),
   and the `c ε > C ε²` contradiction for `0 < ε < c / C`.
2. **Lemma 3 (`block`)**: Collision uniqueness `k X = (k + l) x` for `0 < x < X` (plus forced
   positivity `l > 0` and exact rational formula `k = l x / (X - x)`), forbidden-multiples
   counting bounds (`≥ L / 2`, sharp ceiling bound `(L + d - 1) / d`, and `≥ L / 3` with
   `3 * count ≥ L` for `L ≥ 4`, `d ≥ 2`), and exact frequency-side separation between
   `p < 1/2` (`s_p = +1`) and `p > 1/2` (`s_p = -1`).
3. **Lemma 4 (`gap`)**: Min-cap subadditivity `min (u + v) R ≤ min u R + min v R` for
   `u, v, R ≥ 0`, closure of symmetric subadditive height functions under capping,
   exponential composition into a `SymSubmultWeight`, and the full-cap excess lower bound.
4. **Theorem 5 (`field`)**: Lexicographic interior closure in `{0, ..., N - 1}^d`,
   translation invariance and strict-order properties of `<_lex`, and exact `Nat`
   volume-beats-boundary dominance (`M (r - 1) + C N^{d - 1} < M r` for `N ≥ C r² + 1`
   whenever `M r² ≥ N^d`).
5. **Theorem 7 (`mix`)**: Fair-coin telescoping characterization on doubling orbits
   `y_k = 2^{-k} y_0` (`a(k - 1) - a(k) = 0` for `k ≥ K₀` iff constant tail, exact
   telescoping sum identity, and finite-support iff eventually constant dyadic tail).
-/

-- ============================================================================
-- Section 0: Algebraic Foundations (Zero-Mathlib, Constructive `Init` Only)
-- ============================================================================

/-- Additive abelian group with decidable equality (abstracts the countable subgroup `G ⊆ ℝ`). -/
class AddCommGrp (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  decEq : DecidableEq G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg_cancel : ∀ a : G, add a (neg a) = zero

namespace AddCommGrp

def sub {G : Type} [AddCommGrp G] (a b : G) : G := add a (neg b)

theorem add_zero {G : Type} [AddCommGrp G] (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel {G : Type} [AddCommGrp G] (a : G) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem add_neg_cancel_right {G : Type} [AddCommGrp G] (a b : G) :
    add (add a b) (neg b) = a := by
  rw [add_assoc, add_neg_cancel, add_zero]

theorem add_left_cancel {G : Type} [AddCommGrp G] {a b c : G}
    (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

end AddCommGrp

instance instAddCommGrpInt : AddCommGrp Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  decEq := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg

instance instAddCommGrpRat : AddCommGrp Rat where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  decEq := inferInstance
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := fun a => by rw [Rat.add_comm, Rat.neg_add_cancel]

/-- Linearly ordered commutative integral domain with `0 < 1` and decidable order. -/
class OrdCommDomain (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  le : K → K → Prop
  lt : K → K → Prop
  decLe : DecidableRel le
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : K, le a a
  le_trans : ∀ {a b c : K}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : K}, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ {a b : K} (c : K), le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b : K}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b : K}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

namespace OrdCommDomain

section Ops
variable {K : Type} [OrdCommDomain K]

def sub (a b : K) : K := add a (neg b)

def abs (a : K) : K :=
  letI := decLe (K := K)
  if le zero a then a else neg a

def minVal (a b : K) : K :=
  letI := decLe (K := K)
  if le a b then a else b

def two : K := add one one

def sumList {α : Type} : List α → (α → K) → K
  | [], _ => zero
  | x :: xs, f => add (f x) (sumList xs f)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : neg (zero : K) = zero := by
  apply add_left_cancel (a := (zero : K))
  rw [add_neg_cancel, zero_add]

theorem neg_neg (a : K) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg_cancel]
  have h : add (add a b) (add (neg a) (neg b)) = add (add a (neg a)) (add b (neg b)) := by
    rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
        add_assoc (neg a) b (neg b), ← add_assoc]
  rw [h, add_neg_cancel, add_neg_cancel, zero_add]

theorem mul_zero (a : K) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : K) : sub a a = zero :=
  add_neg_cancel a

theorem sub_zero (a : K) : sub a zero = a := by
  simp [sub, neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  simp [sub, zero_add]

theorem sub_add_cancel (a b : K) : add (sub a b) b = a := by
  simp only [sub]
  rw [add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : K) : sub (add a b) b = a := by
  simp only [sub]
  rw [add_assoc, add_neg_cancel, add_zero]

theorem neg_sub (a b : K) : neg (sub a b) = sub b a := by
  simp only [sub]
  rw [neg_add, neg_neg, add_comm]

theorem mul_sub (a b c : K) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  simp only [sub]
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : K) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  simp only [sub]
  rw [right_distrib, neg_mul]

theorem le_of_lt {a b : K} (h : lt a b) : le a b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : lt a b) : ¬ le b a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : K) : ¬ lt a a := fun h =>
  not_le_of_lt h (le_refl a)

theorem lt_of_le_of_lt {a b c : K} (hab : le a b) (hbc : lt b c) : lt a c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans hab (le_of_lt hbc), ?_⟩
  intro hca
  exact not_le_of_lt hbc (le_trans hca hab)

theorem lt_of_lt_of_le {a b c : K} (hab : lt a b) (hbc : le b c) : lt a c := by
  rw [lt_iff_le_not_le]
  refine ⟨le_trans (le_of_lt hab) hbc, ?_⟩
  intro hca
  exact not_le_of_lt hab (le_trans hbc hca)

theorem lt_trans {a b c : K} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_of_not_le {a b : K} (h : ¬ le a b) : le b a := by
  cases le_total a b with
  | inl hab => exact False.elim (h hab)
  | inr hba => exact hba

theorem lt_of_not_le {a b : K} (h : ¬ le a b) : lt b a :=
  (lt_iff_le_not_le b a).mpr ⟨le_of_not_le h, h⟩

theorem add_le_add_right {a b : K} (h : le a b) (c : K) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : K} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) :=
  le_trans (add_le_add_right hab c) (add_le_add_left b hcd)

theorem le_of_add_le_add_left {a b c : K} (h : le (add c a) (add c b)) : le a b := by
  have h1 := add_le_add_left (neg c) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem sub_nonneg {a b : K} (h : le b a) : le zero (sub a b) := by
  have h1 := add_le_add_right h (neg b)
  rw [add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : le zero (sub a b)) : le b a := by
  have h1 := add_le_add_right h b
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos {a b : K} (h : lt b a) : lt zero (sub a b) := by
  rw [lt_iff_le_not_le]
  refine ⟨sub_nonneg (le_of_lt h), ?_⟩
  intro hle
  have h1 := add_le_add_right hle b
  rw [zero_add, sub_add_cancel] at h1
  exact not_le_of_lt h h1

theorem lt_of_sub_pos {a b : K} (h : lt zero (sub a b)) : lt b a := by
  rw [lt_iff_le_not_le]
  refine ⟨le_of_sub_nonneg (le_of_lt h), ?_⟩
  intro hle
  exact not_le_of_lt h (by
    have h1 := add_le_add_right hle (neg b)
    rw [add_neg_cancel] at h1
    exact h1)

theorem neg_nonneg_of_nonpos {a : K} (h : le a zero) : le zero (neg a) := by
  have h1 := add_le_add_right h (neg a)
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem neg_le_neg {a b : K} (h : le a b) : le (neg b) (neg a) := by
  have h1 := add_le_add_left (neg a) (add_le_add_right h (neg b))
  rw [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  have h1 : le zero (mul c (sub b a)) := mul_nonneg hc (sub_nonneg h)
  rw [mul_sub] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : lt a b) (hc : lt zero c) :
    lt (mul c a) (mul c b) := by
  have h1 : lt zero (mul c (sub b a)) := mul_pos hc (sub_pos h)
  rw [mul_sub] at h1
  exact lt_of_sub_pos h1

theorem mul_lt_mul_of_pos_right {a b c : K} (h : lt a b) (hc : lt zero c) :
    lt (mul a c) (mul b c) := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_right_cancel_of_pos {a b c : K} (hc : lt zero c) (h : mul a c = mul b c) :
    a = b := by
  cases le_total a b with
  | inl hab =>
    cases le_total b a with
    | inl hba => exact le_antisymm hab hba
    | inr _ =>
      by_cases hba : le b a
      · exact le_antisymm hab hba
      · have hlt : lt a b := (lt_iff_le_not_le a b).mpr ⟨hab, hba⟩
        have hmlt := mul_lt_mul_of_pos_right hlt hc
        rw [h] at hmlt
        exact False.elim (lt_irrefl _ hmlt)
  | inr hba =>
    by_cases hab : le a b
    · exact le_antisymm hab hba
    · have hlt : lt b a := (lt_iff_le_not_le b a).mpr ⟨hba, hab⟩
      have hmlt := mul_lt_mul_of_pos_right hlt hc
      rw [h] at hmlt
      exact False.elim (lt_irrefl _ hmlt)

theorem abs_nonneg (a : K) : le zero (abs a) := by
  unfold abs
  split
  · assumption
  · rename_i h
    exact neg_nonneg_of_nonpos (le_of_not_le h)

theorem le_abs_self (a : K) : le a (abs a) := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    have hle : le a zero := le_of_not_le h
    exact le_trans hle (neg_nonneg_of_nonpos hle)

theorem neg_le_abs_self (a : K) : le (neg a) (abs a) := by
  unfold abs
  split
  · rename_i h
    have hneg : le (neg a) zero := by
      have h1 := neg_le_neg h
      rw [neg_zero] at h1
      exact h1
    exact le_trans hneg h
  · exact le_refl (neg a)

theorem abs_le_of_bounds {a b : K} (h1 : le a b) (h2 : le (neg a) b) : le (abs a) b := by
  unfold abs
  split
  · exact h1
  · exact h2

theorem abs_zero : abs (zero : K) = zero := by
  unfold abs
  split
  · rfl
  · rename_i h
    exact False.elim (h (le_refl zero))

theorem abs_of_nonneg {a : K} (h : le zero a) : abs a = a := by
  unfold abs
  split
  · rfl
  · rename_i hn
    exact False.elim (hn h)

theorem abs_neg (a : K) : abs (neg a) = abs a := by
  apply le_antisymm
  · apply abs_le_of_bounds
    · exact neg_le_abs_self a
    · rw [neg_neg]; exact le_abs_self a
  · apply abs_le_of_bounds
    · have h := neg_le_abs_self (neg a); rw [neg_neg] at h; exact h
    · exact le_abs_self (neg a)

theorem abs_add_le (a b : K) : le (abs (add a b)) (add (abs a) (abs b)) := by
  apply abs_le_of_bounds
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · rw [neg_add]
    exact add_le_add (neg_le_abs_self a) (neg_le_abs_self b)

theorem abs_sub_le (a b : K) : le (abs (sub a b)) (add (abs a) (abs b)) := by
  simp only [sub]
  have h := abs_add_le a (neg b)
  rw [abs_neg] at h
  exact h

theorem abs_mul (a b : K) : abs (mul a b) = mul (abs a) (abs b) := by
  letI := decLe (K := K)
  by_cases ha : le zero a <;> by_cases hb : le zero b
  · have hab : le zero (mul a b) := mul_nonneg ha hb
    simp only [abs, ha, hb, hab, ↓reduceIte]
  · have hb0 : le b zero := le_of_not_le hb
    have hnb0 : le zero (neg b) := neg_nonneg_of_nonpos hb0
    have h1 : le zero (mul a (neg b)) := mul_nonneg ha hnb0
    rw [mul_neg] at h1
    by_cases hab : le zero (mul a b)
    · have h0 : mul a b = zero := by
        apply le_antisymm
        · have h2 := neg_le_neg h1
          rw [neg_neg, neg_zero] at h2
          exact h2
        · exact hab
      simp only [abs, ha, hb, ↓reduceIte, mul_neg, h0, neg_zero, le_refl]
    · simp only [abs, ha, hb, hab, ↓reduceIte, mul_neg]
  · have ha0 : le a zero := le_of_not_le ha
    have hna0 : le zero (neg a) := neg_nonneg_of_nonpos ha0
    have h1 : le zero (mul (neg a) b) := mul_nonneg hna0 hb
    rw [neg_mul] at h1
    by_cases hab : le zero (mul a b)
    · have h0 : mul a b = zero := by
        apply le_antisymm
        · have h2 := neg_le_neg h1
          rw [neg_neg, neg_zero] at h2
          exact h2
        · exact hab
      simp only [abs, ha, hb, ↓reduceIte, neg_mul, h0, neg_zero, le_refl]
    · simp only [abs, ha, hb, hab, ↓reduceIte, neg_mul]
  · have ha0 : le a zero := le_of_not_le ha
    have hb0 : le b zero := le_of_not_le hb
    have h1 : le zero (mul (neg a) (neg b)) :=
      mul_nonneg (neg_nonneg_of_nonpos ha0) (neg_nonneg_of_nonpos hb0)
    have h2 : mul (neg a) (neg b) = mul a b := by
      rw [neg_mul, mul_neg, neg_neg]
    rw [h2] at h1
    simp only [abs, ha, hb, h1, ↓reduceIte, h2]

theorem minVal_le_left (a b : K) : le (minVal a b) a := by
  unfold minVal
  split
  · exact le_refl a
  · rename_i h
    exact le_of_not_le h

theorem minVal_le_right (a b : K) : le (minVal a b) b := by
  unfold minVal
  split
  · assumption
  · exact le_refl b

theorem le_minVal {a b c : K} (ha : le c a) (hb : le c b) : le c (minVal a b) := by
  unfold minVal
  split
  · exact ha
  · exact hb

theorem minVal_mono {a₁ a₂ b₁ b₂ : K} (ha : le a₁ a₂) (hb : le b₁ b₂) :
    le (minVal a₁ b₁) (minVal a₂ b₂) :=
  le_minVal (le_trans (minVal_le_left a₁ b₁) ha) (le_trans (minVal_le_right a₁ b₁) hb)

theorem sumList_le {α : Type} (xs : List α) (f g : α → K)
    (h : ∀ x ∈ xs, le (f x) (g x)) : le (sumList xs f) (sumList xs g) := by
  induction xs with
  | nil => exact le_refl zero
  | cons x xs ih =>
    simp only [sumList]
    exact add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem sumList_nonneg {α : Type} (xs : List α) (f : α → K)
    (h : ∀ x ∈ xs, le zero (f x)) : le zero (sumList xs f) := by
  induction xs with
  | nil => exact le_refl zero
  | cons x xs ih =>
    simp only [sumList]
    have h0 : add (zero : K) zero = zero := zero_add zero
    rw [← h0]
    exact add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem abs_sumList_le {α : Type} (xs : List α) (f : α → K) :
    le (abs (sumList xs f)) (sumList xs (fun x => abs (f x))) := by
  induction xs with
  | nil =>
    simp only [sumList, abs_zero]
    exact le_refl zero
  | cons x xs ih =>
    simp only [sumList]
    exact le_trans (abs_add_le (f x) (sumList xs f))
      (add_le_add (le_refl _) ih)

theorem sumList_mul_right {α : Type} (xs : List α) (f : α → K) (c : K) :
    mul (sumList xs f) c = sumList xs (fun x => mul (f x) c) := by
  induction xs with
  | nil => simp only [sumList, zero_mul]
  | cons x xs ih =>
    simp only [sumList, right_distrib, ih]

theorem sumList_mul_left {α : Type} (xs : List α) (c : K) (f : α → K) :
    mul c (sumList xs f) = sumList xs (fun x => mul c (f x)) := by
  induction xs with
  | nil => simp only [sumList, mul_zero]
  | cons x xs ih =>
    simp only [sumList, left_distrib, ih]

theorem sumList_add {α : Type} (xs : List α) (f g : α → K) :
    sumList xs (fun x => add (f x) (g x)) = add (sumList xs f) (sumList xs g) := by
  induction xs with
  | nil => simp only [sumList, zero_add]
  | cons x xs ih =>
    simp only [sumList, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x) (sumList xs f),
        add_assoc (sumList xs f), ← add_assoc]

theorem sumList_zero {α : Type} (xs : List α) :
    sumList xs (fun _ => (zero : K)) = zero := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [sumList, zero_add, ih]

theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → K) :
    sumList xs (fun x => sumList ys (fun y => f x y)) =
      sumList ys (fun y => sumList xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumList]
    exact (sumList_zero ys).symm
  | cons x xs ih =>
    simp only [sumList]
    rw [ih, ← sumList_add]

theorem sumList_congr {α : Type} (xs : List α) {f g : α → K}
    (h : ∀ x ∈ xs, f x = g x) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumList_ite_eq_le {α : Type} [DecidableEq α]
    (us : List α) (hnd : us.Nodup) (target : α) (c : K) (hc : le zero c) :
    le (sumList us (fun u => if target = u then c else zero)) c := by
  induction us with
  | nil =>
    simp only [sumList]
    exact hc
  | cons u us ih =>
    have hnotmem : u ∉ us := (List.nodup_cons.mp hnd).1
    have hnd' : us.Nodup := (List.nodup_cons.mp hnd).2
    simp only [sumList]
    by_cases heq : target = u
    · simp only [heq, ↓reduceIte]
      have hrest : sumList us (fun u' => if u = u' then c else zero) = zero := by
        have hstep : ∀ (vs : List α), u ∉ vs →
            sumList vs (fun u' => if u = u' then c else zero) = zero := by
          intro vs hnm
          induction vs with
          | nil => rfl
          | cons v vs ihv =>
            simp only [sumList]
            have hne : u ≠ v := fun h => hnm (h ▸ List.Mem.head _)
            simp only [hne, ↓reduceIte, zero_add]
            exact ihv (fun hm => hnm (List.Mem.tail _ hm))
        exact hstep us hnotmem
      rw [hrest, add_zero]
      exact le_refl c
    · simp only [heq, ↓reduceIte, zero_add]
      exact ih hnd'

end Ops
end OrdCommDomain

instance instOrdCommDomainInt : OrdCommDomain Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  lt := (· < ·)
  decLe := inferInstance
  decEq := inferInstance
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun c h => by omega
  mul_nonneg := Int.mul_nonneg
  mul_pos := Int.mul_pos
  zero_lt_one := by omega

instance instOrdCommDomainRat : OrdCommDomain Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  lt := (· < ·)
  decLe := inferInstance
  decEq := inferInstance
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := fun a => by rw [Rat.add_comm, Rat.neg_add_cancel]
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  le_antisymm := Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      refine ⟨Rat.le_of_lt h, fun hba => ?_⟩
      exact Rat.not_le.mpr h hba
    · intro ⟨_, hn⟩
      exact Rat.not_le.mp hn
  add_le_add_left := fun c h => (Rat.add_le_add_left).mpr h
  mul_nonneg := fun ha hb => by
    have h := Rat.mul_le_mul_of_nonneg_left hb ha
    rw [Rat.mul_zero] at h
    exact h
  mul_pos := fun ha hb => by
    have h := Rat.mul_lt_mul_of_pos_left hb ha
    rw [Rat.mul_zero] at h
    exact h
  zero_lt_one := by decide

-- ============================================================================
-- Section 1: Lemma 2 (`amplify`) — Weight, Commutator, Convolution & Separation
-- ============================================================================

/-- Symmetric submultiplicative weight `w : G → K` satisfying `w ≥ 1`, `w(0) = 1`,
    `w(-s) = w(s)`, and `w(t + s) ≤ w(t) w(s)` (`papers/arbitrary_bias/main.tex`, Sec. 2). -/
structure SymSubmultWeight (G K : Type) [AddCommGrp G] [OrdCommDomain K] where
  val : G → K
  one_le : ∀ t : G, OrdCommDomain.le OrdCommDomain.one (val t)
  at_zero : val AddCommGrp.zero = OrdCommDomain.one
  symm : ∀ s : G, val (AddCommGrp.neg s) = val s
  submult : ∀ t s : G,
    OrdCommDomain.le (val (AddCommGrp.add t s)) (OrdCommDomain.mul (val t) (val s))

/-- Concrete trivial witness: the constant-1 weight on any `G, K`. -/
def constOneWeight (G K : Type) [AddCommGrp G] [OrdCommDomain K] :
    SymSubmultWeight G K where
  val := fun _ => OrdCommDomain.one
  one_le := fun _ => OrdCommDomain.le_refl _
  at_zero := rfl
  symm := fun _ => rfl
  submult := fun _ _ => by
    rw [OrdCommDomain.one_mul]
    exact OrdCommDomain.le_refl _

/-- Concrete nontrivial witness: `w(n) = 1 + |n|` on `Int → Int`. -/
def linearAbsIntWeight : SymSubmultWeight Int Int where
  val := fun n => 1 + (Int.natAbs n : Int)
  one_le := fun n => by
    show (1 : Int) ≤ 1 + (Int.natAbs n : Int)
    omega
  at_zero := by decide
  symm := fun n => by
    show 1 + (Int.natAbs (-n) : Int) = 1 + (Int.natAbs n : Int)
    rw [Int.natAbs_neg]
  submult := fun t s => by
    show 1 + (Int.natAbs (t + s) : Int) ≤ (1 + (Int.natAbs t : Int)) * (1 + (Int.natAbs s : Int))
    have htri : (Int.natAbs (t + s) : Int) ≤ (Int.natAbs t : Int) + (Int.natAbs s : Int) := by
      have h := Int.natAbs_add_le t s
      omega
    have hprod : 0 ≤ (Int.natAbs t : Int) * (Int.natAbs s : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hexp : (1 + (Int.natAbs t : Int)) * (1 + (Int.natAbs s : Int)) =
        1 + (Int.natAbs t : Int) + (Int.natAbs s : Int) +
          (Int.natAbs t : Int) * (Int.natAbs s : Int) := by
      grind
    omega

/-- Non-vacuity witness theorem for `SymSubmultWeight`. -/
theorem symSubmultWeight_exists_nontrivial :
    ∃ w : SymSubmultWeight Int Int, w.val 1 = 2 ∧ w.val (-1) = 2 :=
  ⟨linearAbsIntWeight, by decide, by decide⟩

section Lemma2
variable {G K : Type} [AddCommGrp G] [OrdCommDomain K]

/-- Every weight value is strictly positive (in particular nonnegative). -/
theorem weight_pos (w : SymSubmultWeight G K) (t : G) :
    OrdCommDomain.lt OrdCommDomain.zero (w.val t) :=
  OrdCommDomain.lt_of_lt_of_le OrdCommDomain.zero_lt_one (w.one_le t)

theorem weight_nonneg (w : SymSubmultWeight G K) (t : G) :
    OrdCommDomain.le OrdCommDomain.zero (w.val t) :=
  OrdCommDomain.le_of_lt (weight_pos w t)

/-- Lemma 2 (two-sided ratio bound, lower direction): `w(t) ≤ w(t + s) * w(s)`. -/
theorem weight_le_shift_mul (w : SymSubmultWeight G K) (t s : G) :
    OrdCommDomain.le (w.val t) (OrdCommDomain.mul (w.val (AddCommGrp.add t s)) (w.val s)) := by
  have h1 := w.submult (AddCommGrp.add t s) (AddCommGrp.neg s)
  rw [AddCommGrp.add_neg_cancel_right, w.symm] at h1
  exact h1

/-- Lemma 2 (full two-sided ratio bound): `w(t) ≤ w(t + s) w(s)` and `w(t + s) ≤ w(t) w(s)`. -/
theorem weight_two_sided_bound (w : SymSubmultWeight G K) (t s : G) :
    OrdCommDomain.le (w.val t) (OrdCommDomain.mul (w.val (AddCommGrp.add t s)) (w.val s)) ∧
    OrdCommDomain.le (w.val (AddCommGrp.add t s)) (OrdCommDomain.mul (w.val t) (w.val s)) :=
  ⟨weight_le_shift_mul w t s, w.submult t s⟩

/-- Lemma 2 (exact commutator bound): `|w(t + s) - w(t)| ≤ (w(s) - 1) * w(t)`.
    Holds over every linearly ordered commutative domain without requiring division. -/
theorem weight_commutator_bound (w : SymSubmultWeight G K) (t s : G) :
    OrdCommDomain.le
      (OrdCommDomain.abs (OrdCommDomain.sub (w.val (AddCommGrp.add t s)) (w.val t)))
      (OrdCommDomain.mul (OrdCommDomain.sub (w.val s) OrdCommDomain.one) (w.val t)) := by
  apply OrdCommDomain.abs_le_of_bounds
  · -- Upper direction: w(t+s) - w(t) ≤ (w(s) - 1) * w(t)
    rw [OrdCommDomain.sub_mul, OrdCommDomain.one_mul, OrdCommDomain.mul_comm (w.val s) (w.val t)]
    exact OrdCommDomain.add_le_add_right (w.submult t s) (OrdCommDomain.neg (w.val t))
  · -- Lower direction: w(t) - w(t+s) ≤ (w(s) - 1) * w(t)
    rw [OrdCommDomain.neg_sub]
    have hws : OrdCommDomain.le OrdCommDomain.zero (OrdCommDomain.sub (w.val s) OrdCommDomain.one) :=
      OrdCommDomain.sub_nonneg (w.one_le s)
    cases OrdCommDomain.le_total (w.val (AddCommGrp.add t s)) (w.val t) with
    | inl hle =>
      -- Since w(t+s) ≤ w(t) and w(t) ≤ w(t+s) * w(s),
      -- w(t) - w(t+s) ≤ (w(s) - 1) * w(t+s) ≤ (w(s) - 1) * w(t).
      have h1 : OrdCommDomain.le
          (OrdCommDomain.sub (w.val t) (w.val (AddCommGrp.add t s)))
          (OrdCommDomain.mul (OrdCommDomain.sub (w.val s) OrdCommDomain.one)
            (w.val (AddCommGrp.add t s))) := by
        rw [OrdCommDomain.sub_mul, OrdCommDomain.one_mul,
            OrdCommDomain.mul_comm (w.val s) (w.val (AddCommGrp.add t s))]
        exact OrdCommDomain.add_le_add_right (weight_le_shift_mul w t s)
          (OrdCommDomain.neg (w.val (AddCommGrp.add t s)))
      exact OrdCommDomain.le_trans h1 (OrdCommDomain.mul_le_mul_of_nonneg_left hle hws)
    | inr hge =>
      -- Since w(t) ≤ w(t+s), w(t) - w(t+s) ≤ 0 ≤ (w(s) - 1) * w(t).
      have hnonpos : OrdCommDomain.le
          (OrdCommDomain.sub (w.val t) (w.val (AddCommGrp.add t s))) OrdCommDomain.zero := by
        have h1 := OrdCommDomain.add_le_add_right hge
          (OrdCommDomain.neg (w.val (AddCommGrp.add t s)))
        rw [OrdCommDomain.add_neg_cancel] at h1
        exact h1
      have hrhs : OrdCommDomain.le OrdCommDomain.zero
          (OrdCommDomain.mul (OrdCommDomain.sub (w.val s) OrdCommDomain.one) (w.val t)) :=
        OrdCommDomain.mul_nonneg hws (weight_nonneg w t)
      exact OrdCommDomain.le_trans hnonpos hrhs

/-- Finite-support discrete convolution on `G` evaluated at frequency `u`. -/
def convOn (S T : List G) (f g : G → K) (u : G) : K :=
  letI := AddCommGrp.decEq (G := G)
  OrdCommDomain.sumList S (fun s =>
    OrdCommDomain.sumList T (fun t =>
      if AddCommGrp.add s t = u then OrdCommDomain.mul (f s) (g t) else OrdCommDomain.zero))

/-- Lemma 2 (weighted convolution submultiplicativity for finite sums):
    `∑_{u ∈ U} |(f * g)_u| w(u) ≤ (∑_{s ∈ S} |f_s| w(s)) (∑_{t ∈ T} |g_t| w(t))`. -/
theorem weighted_conv_submult (w : SymSubmultWeight G K)
    (S T U : List G) (hU : U.Nodup) (f g : G → K) :
    OrdCommDomain.le
      (OrdCommDomain.sumList U (fun u =>
        OrdCommDomain.mul (OrdCommDomain.abs (convOn S T f g u)) (w.val u)))
      (OrdCommDomain.mul
        (OrdCommDomain.sumList S (fun s => OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s)))
        (OrdCommDomain.sumList T (fun t => OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t)))) := by
  letI := AddCommGrp.decEq (G := G)
  -- Step 1: Bound each term `|(f * g)_u| * w(u)` using triangle inequality & `w(s+t) ≤ w(s) w(t)`.
  have hpoint : ∀ u ∈ U,
      OrdCommDomain.le
        (OrdCommDomain.mul (OrdCommDomain.abs (convOn S T f g u)) (w.val u))
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s))
                (OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t))
            else OrdCommDomain.zero))) := by
    intro u _
    have htri1 := OrdCommDomain.abs_sumList_le S (fun s =>
      OrdCommDomain.sumList T (fun t =>
        if AddCommGrp.add s t = u then OrdCommDomain.mul (f s) (g t) else OrdCommDomain.zero))
    have htri2 : OrdCommDomain.le
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.abs (OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then OrdCommDomain.mul (f s) (g t) else OrdCommDomain.zero))))
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.sumList T (fun t =>
            OrdCommDomain.abs (if AddCommGrp.add s t = u then OrdCommDomain.mul (f s) (g t) else OrdCommDomain.zero)))) :=
      OrdCommDomain.sumList_le S _ _ (fun s _ => OrdCommDomain.abs_sumList_le T _)
    have htri := OrdCommDomain.le_trans htri1 htri2
    have hmul := OrdCommDomain.mul_le_mul_of_nonneg_right htri (weight_nonneg w u)
    rw [OrdCommDomain.sumList_mul_right] at hmul
    apply OrdCommDomain.le_trans hmul
    apply OrdCommDomain.sumList_le S
    intro s _
    rw [OrdCommDomain.sumList_mul_right]
    apply OrdCommDomain.sumList_le T
    intro t _
    by_cases hst : AddCommGrp.add s t = u
    · simp only [hst, ↓reduceIte, OrdCommDomain.abs_mul]
      rw [← hst]
      have hfg_nn : OrdCommDomain.le OrdCommDomain.zero
          (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (OrdCommDomain.abs (g t))) :=
        OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _) (OrdCommDomain.abs_nonneg _)
      have hw := OrdCommDomain.mul_le_mul_of_nonneg_left (w.submult s t) hfg_nn
      have hrearr :
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (OrdCommDomain.abs (g t)))
            (OrdCommDomain.mul (w.val s) (w.val t)) =
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s))
            (OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t)) := by
        rw [OrdCommDomain.mul_assoc, ← OrdCommDomain.mul_assoc (OrdCommDomain.abs (g t)),
            OrdCommDomain.mul_comm (OrdCommDomain.abs (g t)) (w.val s),
            OrdCommDomain.mul_assoc (w.val s), ← OrdCommDomain.mul_assoc]
      rw [hrearr] at hw
      exact hw
    · simp only [hst, ↓reduceIte, OrdCommDomain.abs_zero, OrdCommDomain.zero_mul]
      exact OrdCommDomain.le_refl _
  -- Step 2: Sum over `u ∈ U`, swap sums, and use `U.Nodup` so each `(s, t)` hits at most one `u`.
  have hsum := OrdCommDomain.sumList_le U _ _ hpoint
  apply OrdCommDomain.le_trans hsum
  rw [OrdCommDomain.sumList_swap U S]
  have hswap2 :
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList U (fun u =>
          OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s))
                (OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t))
            else OrdCommDomain.zero))) =
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.sumList U (fun u =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s))
                (OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t))
            else OrdCommDomain.zero))) :=
    OrdCommDomain.sumList_congr S (fun s _ => OrdCommDomain.sumList_swap U T _)
  rw [hswap2]
  have hfactor :
      OrdCommDomain.mul
        (OrdCommDomain.sumList S (fun s => OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s)))
        (OrdCommDomain.sumList T (fun t => OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t))) =
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (f s)) (w.val s))
            (OrdCommDomain.mul (OrdCommDomain.abs (g t)) (w.val t)))) := by
    rw [OrdCommDomain.sumList_mul_right]
    exact OrdCommDomain.sumList_congr S (fun s _ => OrdCommDomain.sumList_mul_left T _ _)
  rw [hfactor]
  apply OrdCommDomain.sumList_le S
  intro s _
  apply OrdCommDomain.sumList_le T
  intro t _
  apply OrdCommDomain.sumList_ite_eq_le U hU (AddCommGrp.add s t)
  exact OrdCommDomain.mul_nonneg
    (OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _) (weight_nonneg w s))
    (OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _) (weight_nonneg w t))

/-- Finite-support commutator `(W (D * R) - D * (W R))_u` appearing in Lemma 2. -/
def commOn (w : SymSubmultWeight G K) (S T : List G) (D R : G → K) (u : G) : K :=
  letI := AddCommGrp.decEq (G := G)
  OrdCommDomain.sumList S (fun s =>
    OrdCommDomain.sumList T (fun t =>
      if AddCommGrp.add s t = u then
        OrdCommDomain.mul (OrdCommDomain.mul (D s) (R t))
          (OrdCommDomain.sub (w.val (AddCommGrp.add t s)) (w.val t))
      else OrdCommDomain.zero))

/-- Lemma 2 (commutator norm bound):
    `‖W (D * R) - D * (W R)‖ ≤ (∑_s |D_s| (w(s) - 1)) · (∑_t |R_t| w(t))`. -/
theorem weighted_commutator_norm_bound (w : SymSubmultWeight G K)
    (S T U : List G) (hU : U.Nodup) (D R : G → K) :
    OrdCommDomain.le
      (OrdCommDomain.sumList U (fun u => OrdCommDomain.abs (commOn w S T D R u)))
      (OrdCommDomain.mul
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.mul (OrdCommDomain.abs (D s))
            (OrdCommDomain.sub (w.val s) OrdCommDomain.one)))
        (OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t)))) := by
  letI := AddCommGrp.decEq (G := G)
  have hpoint : ∀ u ∈ U,
      OrdCommDomain.le
        (OrdCommDomain.abs (commOn w S T D R u))
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (D s))
                  (OrdCommDomain.sub (w.val s) OrdCommDomain.one))
                (OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t))
            else OrdCommDomain.zero))) := by
    intro u _
    have htri1 := OrdCommDomain.abs_sumList_le S (fun s =>
      OrdCommDomain.sumList T (fun t =>
        if AddCommGrp.add s t = u then
          OrdCommDomain.mul (OrdCommDomain.mul (D s) (R t))
            (OrdCommDomain.sub (w.val (AddCommGrp.add t s)) (w.val t))
        else OrdCommDomain.zero))
    have htri2 : OrdCommDomain.le
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.abs (OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul (OrdCommDomain.mul (D s) (R t))
                (OrdCommDomain.sub (w.val (AddCommGrp.add t s)) (w.val t))
            else OrdCommDomain.zero))))
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.sumList T (fun t =>
            OrdCommDomain.abs (if AddCommGrp.add s t = u then
              OrdCommDomain.mul (OrdCommDomain.mul (D s) (R t))
                (OrdCommDomain.sub (w.val (AddCommGrp.add t s)) (w.val t))
            else OrdCommDomain.zero)))) :=
      OrdCommDomain.sumList_le S _ _ (fun s _ => OrdCommDomain.abs_sumList_le T _)
    apply OrdCommDomain.le_trans (OrdCommDomain.le_trans htri1 htri2)
    apply OrdCommDomain.sumList_le S
    intro s _
    apply OrdCommDomain.sumList_le T
    intro t _
    by_cases hst : AddCommGrp.add s t = u
    · simp only [hst, ↓reduceIte, OrdCommDomain.abs_mul]
      have hDR_nn : OrdCommDomain.le OrdCommDomain.zero
          (OrdCommDomain.mul (OrdCommDomain.abs (D s)) (OrdCommDomain.abs (R t))) :=
        OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _) (OrdCommDomain.abs_nonneg _)
      have hcb := OrdCommDomain.mul_le_mul_of_nonneg_left (weight_commutator_bound w t s) hDR_nn
      have hrearr :
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (D s)) (OrdCommDomain.abs (R t)))
            (OrdCommDomain.mul (OrdCommDomain.sub (w.val s) OrdCommDomain.one) (w.val t)) =
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (D s))
              (OrdCommDomain.sub (w.val s) OrdCommDomain.one))
            (OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t)) := by
        rw [OrdCommDomain.mul_assoc,
            ← OrdCommDomain.mul_assoc (OrdCommDomain.abs (R t)),
            OrdCommDomain.mul_comm (OrdCommDomain.abs (R t))
              (OrdCommDomain.sub (w.val s) OrdCommDomain.one),
            OrdCommDomain.mul_assoc (OrdCommDomain.sub (w.val s) OrdCommDomain.one),
            ← OrdCommDomain.mul_assoc]
      rw [hrearr] at hcb
      exact hcb
    · simp only [hst, ↓reduceIte, OrdCommDomain.abs_zero]
      exact OrdCommDomain.le_refl _
  apply OrdCommDomain.le_trans (OrdCommDomain.sumList_le U _ _ hpoint)
  rw [OrdCommDomain.sumList_swap U S]
  have hswap2 :
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList U (fun u =>
          OrdCommDomain.sumList T (fun t =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (D s))
                  (OrdCommDomain.sub (w.val s) OrdCommDomain.one))
                (OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t))
            else OrdCommDomain.zero))) =
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.sumList U (fun u =>
            if AddCommGrp.add s t = u then
              OrdCommDomain.mul
                (OrdCommDomain.mul (OrdCommDomain.abs (D s))
                  (OrdCommDomain.sub (w.val s) OrdCommDomain.one))
                (OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t))
            else OrdCommDomain.zero))) :=
    OrdCommDomain.sumList_congr S (fun s _ => OrdCommDomain.sumList_swap U T _)
  rw [hswap2]
  have hfactor :
      OrdCommDomain.mul
        (OrdCommDomain.sumList S (fun s =>
          OrdCommDomain.mul (OrdCommDomain.abs (D s))
            (OrdCommDomain.sub (w.val s) OrdCommDomain.one)))
        (OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t))) =
      OrdCommDomain.sumList S (fun s =>
        OrdCommDomain.sumList T (fun t =>
          OrdCommDomain.mul
            (OrdCommDomain.mul (OrdCommDomain.abs (D s))
              (OrdCommDomain.sub (w.val s) OrdCommDomain.one))
            (OrdCommDomain.mul (OrdCommDomain.abs (R t)) (w.val t)))) := by
    rw [OrdCommDomain.sumList_mul_right]
    exact OrdCommDomain.sumList_congr S (fun s _ => OrdCommDomain.sumList_mul_left T _ _)
  rw [hfactor]
  apply OrdCommDomain.sumList_le S
  intro s _
  apply OrdCommDomain.sumList_le T
  intro t _
  apply OrdCommDomain.sumList_ite_eq_le U hU (AddCommGrp.add s t)
  exact OrdCommDomain.mul_nonneg
    (OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _)
      (OrdCommDomain.sub_nonneg (w.one_le s)))
    (OrdCommDomain.mul_nonneg (OrdCommDomain.abs_nonneg _) (weight_nonneg w t))

/-- Lemma 2 (exact finite-support disjoint-translate separation, general ordered domain):
    if `2 * η < |s - s'|` for all distinct `s, s' ∈ S₁`, then `(s, t) ↦ s + t` is injective
    on `S₁ × [-η, η]`. -/
theorem disjoint_translate_injective
    (S₁ : List K) (η : K)
    (hsep : ∀ s ∈ S₁, ∀ s' ∈ S₁, s ≠ s' →
      OrdCommDomain.lt (OrdCommDomain.mul OrdCommDomain.two η)
        (OrdCommDomain.abs (OrdCommDomain.sub s s')))
    {s s' t t' : K}
    (hs : s ∈ S₁) (hs' : s' ∈ S₁)
    (ht : OrdCommDomain.le (OrdCommDomain.abs t) η)
    (ht' : OrdCommDomain.le (OrdCommDomain.abs t') η)
    (heq : OrdCommDomain.add s t = OrdCommDomain.add s' t') :
    s = s' ∧ t = t' := by
  letI := OrdCommDomain.decEq (K := K)
  have hseq : s = s' := by
    by_cases h : s = s'
    · exact h
    · exfalso
      have hgap := hsep s hs s' hs' h
      have hdiff : OrdCommDomain.sub s s' = OrdCommDomain.sub t' t := by
        have h1 := congrArg (fun x => OrdCommDomain.add x (OrdCommDomain.neg s')) heq
        have h2 := congrArg (fun x => OrdCommDomain.add x (OrdCommDomain.neg t)) h1
        have hl : OrdCommDomain.add
            (OrdCommDomain.add (OrdCommDomain.add s t) (OrdCommDomain.neg s'))
            (OrdCommDomain.neg t) = OrdCommDomain.sub s s' := by
          simp only [OrdCommDomain.sub]
          rw [OrdCommDomain.add_assoc (OrdCommDomain.add s t),
              OrdCommDomain.add_comm (OrdCommDomain.neg s') (OrdCommDomain.neg t),
              ← OrdCommDomain.add_assoc (OrdCommDomain.add s t),
              OrdCommDomain.add_assoc s t, OrdCommDomain.add_neg_cancel,
              OrdCommDomain.add_zero]
        have hr : OrdCommDomain.add
            (OrdCommDomain.add (OrdCommDomain.add s' t') (OrdCommDomain.neg s'))
            (OrdCommDomain.neg t) = OrdCommDomain.sub t' t := by
          simp only [OrdCommDomain.sub]
          rw [OrdCommDomain.add_comm s' t', OrdCommDomain.add_assoc t' s',
              OrdCommDomain.add_neg_cancel, OrdCommDomain.add_zero]
        rw [hl, hr] at h2
        exact h2
      have hle : OrdCommDomain.le
          (OrdCommDomain.abs (OrdCommDomain.sub s s'))
          (OrdCommDomain.mul OrdCommDomain.two η) := by
        rw [hdiff]
        have htri := OrdCommDomain.abs_sub_le t' t
        have h2η : OrdCommDomain.mul OrdCommDomain.two η = OrdCommDomain.add η η := by
          simp only [OrdCommDomain.two]
          rw [OrdCommDomain.right_distrib, OrdCommDomain.one_mul]
        rw [h2η]
        exact OrdCommDomain.le_trans htri (OrdCommDomain.add_le_add ht' ht)
      exact OrdCommDomain.not_le_of_lt hgap hle
  refine ⟨hseq, ?_⟩
  rw [hseq] at heq
  exact OrdCommDomain.add_left_cancel heq

/-- Lemma 2 (`c ε > C ε²` dominance over any ordered domain):
    for `0 < ε` and `C * ε < c`, we have `C * ε² < c * ε`. -/
theorem linear_beats_quadratic
    {c C ε : K} (hε : OrdCommDomain.lt OrdCommDomain.zero ε)
    (hsmall : OrdCommDomain.lt (OrdCommDomain.mul C ε) c) :
    OrdCommDomain.lt
      (OrdCommDomain.mul C (OrdCommDomain.mul ε ε))
      (OrdCommDomain.mul c ε) := by
  rw [← OrdCommDomain.mul_assoc]
  exact OrdCommDomain.mul_lt_mul_of_pos_right hsmall hε

/-- Lemma 2 (`c ε > C ε²` contradiction): no quantity `x` can simultaneously satisfy
    `c * ε ≤ x` and `x ≤ C * ε²` once `0 < ε` and `C * ε < c`. -/
theorem linear_beats_quadratic_contradiction
    {c C ε x : K} (hε : OrdCommDomain.lt OrdCommDomain.zero ε)
    (hsmall : OrdCommDomain.lt (OrdCommDomain.mul C ε) c) :
    ¬ (OrdCommDomain.le (OrdCommDomain.mul c ε) x ∧
       OrdCommDomain.le x (OrdCommDomain.mul C (OrdCommDomain.mul ε ε))) := by
  intro ⟨hlo, hhi⟩
  have hle : OrdCommDomain.le (OrdCommDomain.mul c ε)
      (OrdCommDomain.mul C (OrdCommDomain.mul ε ε)) :=
    OrdCommDomain.le_trans hlo hhi
  exact OrdCommDomain.not_le_of_lt (linear_beats_quadratic hε hsmall) hle

end Lemma2

private theorem rat_sub_eq_domain_sub (a b : Rat) : a - b = OrdCommDomain.sub a b :=
  Rat.sub_eq_add_neg a b

private theorem rat_two_eq_domain_two : (2 : Rat) = OrdCommDomain.two :=
  Rat.intCast_add 1 1

private theorem rat_inv_pos {x : Rat} (hx : (0 : Rat) < x) : (0 : Rat) < x⁻¹ := by
  have hne : x ≠ 0 := fun h => by
    rw [h] at hx
    exact (by decide : ¬ ((0 : Rat) < 0)) hx
  by_cases hle : x⁻¹ ≤ 0
  · exfalso
    have h := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hx)
    rw [Rat.mul_inv_cancel x hne, Rat.mul_zero] at h
    exact (by decide : ¬ ((1 : Rat) ≤ 0)) h
  · exact Rat.not_le.mp hle

private theorem rat_inv_lt_inv {a b : Rat} (ha : (0 : Rat) < a) (hab : a < b) :
    b⁻¹ < a⁻¹ := by
  have hb : (0 : Rat) < b := OrdCommDomain.lt_trans (K := Rat) ha hab
  have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; exact (by decide : ¬ ((0 : Rat) < 0)) ha
  have hb_ne : b ≠ 0 := fun h => by rw [h] at hb; exact (by decide : ¬ ((0 : Rat) < 0)) hb
  have h1 := Rat.mul_lt_mul_of_pos_left hab (rat_inv_pos ha)
  rw [Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha_ne] at h1
  have h2 := Rat.mul_lt_mul_of_pos_right h1 (rat_inv_pos hb)
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb_ne, Rat.mul_one] at h2
  exact h2

/-- Exact `Rat` ratio inequality behind Lemma 2: `(w - 1) / w ≤ w - 1` whenever `1 ≤ w`. -/
theorem rat_commutator_ratio_le {w : Rat} (hw : (1 : Rat) ≤ w) :
    (w - 1) / w ≤ w - 1 := by
  have hw_pos : (0 : Rat) < w := OrdCommDomain.lt_of_lt_of_le (K := Rat) (by decide : (0 : Rat) < 1) hw
  have hw_ne : w ≠ 0 := fun h => by
    rw [h] at hw_pos
    exact (by decide : ¬ ((0 : Rat) < 0)) hw_pos
  have h1 : (w - 1) * 1 ≤ (w - 1) * w := by
    have hwm1 : (0 : Rat) ≤ w - 1 := by
      rw [rat_sub_eq_domain_sub]
      exact OrdCommDomain.sub_nonneg (K := Rat) hw
    exact Rat.mul_le_mul_of_nonneg_left hw hwm1
  have hinv_pos : (0 : Rat) < w⁻¹ := rat_inv_pos hw_pos
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hinv_pos)
  have hl : w⁻¹ * ((w - 1) * 1) = (w - 1) / w := by
    rw [Rat.mul_one, Rat.mul_comm, Rat.div_def]
  have hr : w⁻¹ * ((w - 1) * w) = w - 1 := by
    rw [Rat.mul_comm (w - 1) w, ← Rat.mul_assoc, Rat.mul_comm w⁻¹ w,
        Rat.mul_inv_cancel w hw_ne, Rat.one_mul]
  rw [hl, hr] at h2
  exact h2

/-- Exact `Rat` disjoint-translate separation with explicit `1/2` factor. -/
theorem disjoint_translate_injective_rat
    (S₁ : List Rat) (η : Rat)
    (hsep : ∀ s ∈ S₁, ∀ s' ∈ S₁, s ≠ s' → η < OrdCommDomain.abs (s - s') / 2)
    {s s' t t' : Rat}
    (hs : s ∈ S₁) (hs' : s' ∈ S₁)
    (ht : OrdCommDomain.abs t ≤ η)
    (ht' : OrdCommDomain.abs t' ≤ η)
    (heq : s + t = s' + t') :
    s = s' ∧ t = t' := by
  apply disjoint_translate_injective (K := Rat) S₁ η
  · intro a ha b hb hne
    have h := hsep a ha b hb hne
    have h2pos : (0 : Rat) < 2 := by decide
    have hmul := Rat.mul_lt_mul_of_pos_left h h2pos
    have hcancel : (2 : Rat) * (OrdCommDomain.abs (a - b) / 2) = OrdCommDomain.abs (a - b) := by
      rw [Rat.div_def, Rat.mul_comm (OrdCommDomain.abs (a - b)), ← Rat.mul_assoc,
          Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
    rw [hcancel] at hmul
    show (OrdCommDomain.two : Rat) * η < OrdCommDomain.abs (OrdCommDomain.sub a b)
    rw [← rat_two_eq_domain_two, ← rat_sub_eq_domain_sub]
    exact hmul
  · exact hs
  · exact hs'
  · exact ht
  · exact ht'
  · exact heq

/-- Constructive minimum positive half-gap helper for a finite list of rationals. -/
def minGapFrom (x : Rat) : List Rat → Rat
  | [] => 1
  | y :: ys =>
    let rest := minGapFrom x ys
    if x = y then rest else OrdCommDomain.minVal (OrdCommDomain.abs (x - y)) rest

theorem minGapFrom_pos (x : Rat) (ys : List Rat) : (0 : Rat) < minGapFrom x ys := by
  induction ys with
  | nil => show (0 : Rat) < 1; decide
  | cons y ys ih =>
    simp only [minGapFrom]
    split
    · exact ih
    · rename_i hne
      have habs : (0 : Rat) < OrdCommDomain.abs (x - y) := by
        have hnn := OrdCommDomain.abs_nonneg (K := Rat) (x - y)
        by_cases hz : OrdCommDomain.abs (x - y) ≤ 0
        · exfalso
          have heq0 : OrdCommDomain.abs (x - y) = 0 := Rat.le_antisymm hz hnn
          have h1 := OrdCommDomain.le_abs_self (K := Rat) (x - y)
          have h2 := OrdCommDomain.neg_le_abs_self (K := Rat) (x - y)
          rw [heq0] at h1 h2
          have hsub0 : x - y = 0 := by
            apply Rat.le_antisymm h1
            have h3 := OrdCommDomain.neg_le_neg (K := Rat) h2
            rw [OrdCommDomain.neg_neg (K := Rat)] at h3
            have hnz : OrdCommDomain.neg (0 : Rat) = 0 := OrdCommDomain.neg_zero (K := Rat)
            rw [hnz] at h3
            exact h3
          have hxy : x = y := by
            rw [rat_sub_eq_domain_sub] at hsub0
            have := congrArg (· + y) hsub0
            change OrdCommDomain.add (OrdCommDomain.sub x y) y = 0 + y at this
            rw [OrdCommDomain.sub_add_cancel (K := Rat), Rat.zero_add] at this
            exact this
          exact hne hxy
        · exact Rat.not_le.mp hz
      unfold OrdCommDomain.minVal
      split
      · exact habs
      · exact ih

theorem minGapFrom_le (x : Rat) (ys : List Rat) :
    ∀ y ∈ ys, x ≠ y → minGapFrom x ys ≤ OrdCommDomain.abs (x - y) := by
  induction ys with
  | nil => intro _ hm; cases hm
  | cons z zs ih =>
    intro y hm hne
    simp only [minGapFrom]
    cases hm with
    | head =>
      simp only [hne, ↓reduceIte]
      exact OrdCommDomain.minVal_le_left (K := Rat) _ _
    | tail _ hm' =>
      split
      · exact ih y hm' hne
      · exact Rat.le_trans (OrdCommDomain.minVal_le_right (K := Rat) _ _) (ih y hm' hne)

/-- Constructive minimum positive pairwise gap of a finite rational list `S₁`. -/
def minPairGap : List Rat → Rat
  | [] => 1
  | x :: xs => OrdCommDomain.minVal (minGapFrom x xs) (minPairGap xs)

theorem minPairGap_pos (xs : List Rat) : (0 : Rat) < minPairGap xs := by
  induction xs with
  | nil => show (0 : Rat) < 1; decide
  | cons x xs ih =>
    simp only [minPairGap]
    unfold OrdCommDomain.minVal
    split
    · exact minGapFrom_pos x xs
    · exact ih

theorem minPairGap_le (xs : List Rat) :
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → minPairGap xs ≤ OrdCommDomain.abs (a - b) := by
  induction xs with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    intro a ha b hb hne
    simp only [minPairGap]
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hb' =>
        exact Rat.le_trans (OrdCommDomain.minVal_le_left (K := Rat) _ _)
          (minGapFrom_le x xs b hb' hne)
    | tail _ ha' =>
      cases hb with
      | head =>
        have hba : OrdCommDomain.abs (x - a) = OrdCommDomain.abs (a - x) := by
          rw [rat_sub_eq_domain_sub, rat_sub_eq_domain_sub]
          have h := OrdCommDomain.abs_neg (K := Rat) (OrdCommDomain.sub a x)
          rw [OrdCommDomain.neg_sub (K := Rat)] at h
          exact h
        rw [← hba]
        exact Rat.le_trans (OrdCommDomain.minVal_le_left (K := Rat) _ _)
          (minGapFrom_le x xs a ha' (Ne.symm hne))
      | tail _ hb' =>
        exact Rat.le_trans (OrdCommDomain.minVal_le_right (K := Rat) _ _)
          (ih a ha' b hb' hne)

/-- Lemma 2 (constructive existence of separating radius): every finite set `S₁ : List Rat`
    admits an explicit `η > 0` (namely `minPairGap S₁ / 3`) making `(s, t) ↦ s + t`
    injective on `S₁ × [-η, η]`. -/
theorem exists_disjoint_translate_radius_rat (S₁ : List Rat) :
    ∃ η : Rat, 0 < η ∧
      ∀ s ∈ S₁, ∀ s' ∈ S₁, s ≠ s' → η < OrdCommDomain.abs (s - s') / 2 := by
  refine ⟨minPairGap S₁ / 3, ?_, ?_⟩
  · have hpos := minPairGap_pos S₁
    have hinv : (0 : Rat) < (3 : Rat)⁻¹ := rat_inv_pos (by decide : (0 : Rat) < 3)
    have h := Rat.mul_lt_mul_of_pos_left hpos hinv
    rw [Rat.mul_zero, Rat.mul_comm, ← Rat.div_def] at h
    exact h
  · intro s hs s' hs' hne
    have hgap : minPairGap S₁ ≤ OrdCommDomain.abs (s - s') := minPairGap_le S₁ s hs s' hs' hne
    have hpos := minPairGap_pos S₁
    have hlt_frac : (3 : Rat)⁻¹ < (2 : Rat)⁻¹ :=
      rat_inv_lt_inv (by decide : (0 : Rat) < 2) (by decide : (2 : Rat) < 3)
    have h1 : minPairGap S₁ / 3 < minPairGap S₁ / 2 := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_lt_mul_of_pos_left hlt_frac hpos
    have h2 : minPairGap S₁ / 2 ≤ OrdCommDomain.abs (s - s') / 2 := by
      rw [Rat.div_def, Rat.div_def, Rat.mul_comm _ (2 : Rat)⁻¹, Rat.mul_comm _ (2 : Rat)⁻¹]
      exact Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt (rat_inv_pos (by decide : (0 : Rat) < 2)))
    exact OrdCommDomain.lt_of_lt_of_le (K := Rat) h1 h2

/-- Lemma 2 (`0 < ε < c / C` contradiction over `Rat`). -/
theorem linear_beats_quadratic_contradiction_rat
    {c C ε x : Rat} (hC : 0 < C) (hε : 0 < ε) (hsmall : ε < c / C) :
    ¬ (c * ε ≤ x ∧ x ≤ C * (ε * ε)) := by
  have hCne : C ≠ 0 := fun h => by
    rw [h] at hC
    exact (by decide : ¬ ((0 : Rat) < 0)) hC
  have hCε : C * ε < c := by
    have h := Rat.mul_lt_mul_of_pos_left hsmall hC
    have hcancel : C * (c / C) = c := by
      rw [Rat.div_def, Rat.mul_comm c C⁻¹, ← Rat.mul_assoc,
          Rat.mul_inv_cancel C hCne, Rat.one_mul]
    rw [hcancel] at h
    exact h
  exact linear_beats_quadratic_contradiction (K := Rat) hε hCε

-- ============================================================================
-- Section 2: Lemma 3 (`block`) — Collision Uniqueness, Counting & Side Split
-- ============================================================================

section Lemma3
variable {K : Type} [OrdCommDomain K]

/-- Lemma 3 (collision uniqueness): for `0 < x < X` and any shift `l`, the collision
    equation `k * X = (k + l) * x` determines `k` uniquely (at most one solution per `(x, l)`). -/
theorem collision_unique {x X l k₁ k₂ : K}
    (hxX : OrdCommDomain.lt x X)
    (h1 : OrdCommDomain.mul k₁ X = OrdCommDomain.mul (OrdCommDomain.add k₁ l) x)
    (h2 : OrdCommDomain.mul k₂ X = OrdCommDomain.mul (OrdCommDomain.add k₂ l) x) :
    k₁ = k₂ := by
  have hgap : OrdCommDomain.lt OrdCommDomain.zero (OrdCommDomain.sub X x) :=
    OrdCommDomain.sub_pos hxX
  have heq1 : OrdCommDomain.mul k₁ (OrdCommDomain.sub X x) = OrdCommDomain.mul l x := by
    rw [OrdCommDomain.mul_sub, h1, OrdCommDomain.right_distrib,
        OrdCommDomain.add_comm (OrdCommDomain.mul k₁ x), OrdCommDomain.add_sub_cancel]
  have heq2 : OrdCommDomain.mul k₂ (OrdCommDomain.sub X x) = OrdCommDomain.mul l x := by
    rw [OrdCommDomain.mul_sub, h2, OrdCommDomain.right_distrib,
        OrdCommDomain.add_comm (OrdCommDomain.mul k₂ x), OrdCommDomain.add_sub_cancel]
  exact OrdCommDomain.mul_right_cancel_of_pos hgap (heq1.trans heq2.symm)

/-- Lemma 3 (smaller-length collisions force `l > 0`): if `0 < k` and `0 < x < X`,
    then `k * X = (k + l) * x` forces `0 < l`. -/
theorem collision_forces_shift_pos {x X k l : K}
    (hk : OrdCommDomain.lt OrdCommDomain.zero k)
    (hx : OrdCommDomain.lt OrdCommDomain.zero x)
    (hxX : OrdCommDomain.lt x X)
    (hcoll : OrdCommDomain.mul k X = OrdCommDomain.mul (OrdCommDomain.add k l) x) :
    OrdCommDomain.lt OrdCommDomain.zero l := by
  have hlx : OrdCommDomain.mul l x = OrdCommDomain.mul k (OrdCommDomain.sub X x) := by
    rw [OrdCommDomain.mul_sub, hcoll, OrdCommDomain.right_distrib,
        OrdCommDomain.add_comm (OrdCommDomain.mul k x), OrdCommDomain.add_sub_cancel]
  have hpos : OrdCommDomain.lt OrdCommDomain.zero (OrdCommDomain.mul l x) := by
    rw [hlx]
    exact OrdCommDomain.mul_pos hk (OrdCommDomain.sub_pos hxX)
  by_cases hle : OrdCommDomain.le l OrdCommDomain.zero
  · exfalso
    have hnl : OrdCommDomain.le OrdCommDomain.zero (OrdCommDomain.neg l) :=
      OrdCommDomain.neg_nonneg_of_nonpos hle
    have h1 := OrdCommDomain.mul_nonneg hnl (OrdCommDomain.le_of_lt hx)
    rw [OrdCommDomain.neg_mul] at h1
    have h2 := OrdCommDomain.neg_le_neg h1
    rw [OrdCommDomain.neg_neg, OrdCommDomain.neg_zero] at h2
    exact OrdCommDomain.not_le_of_lt hpos h2
  · exact OrdCommDomain.lt_of_not_le hle

/-- Bias side sign `s_p = +1` if `2 * p < 1` (`p < 1/2`) and `-1` otherwise (`p > 1/2`). -/
def biasSign (p : K) : K :=
  letI := OrdCommDomain.decLe (K := K)
  if OrdCommDomain.le OrdCommDomain.one (OrdCommDomain.mul OrdCommDomain.two p) then
    OrdCommDomain.neg OrdCommDomain.one
  else
    OrdCommDomain.one

theorem biasSign_lt_half {p : K}
    (hp : OrdCommDomain.lt (OrdCommDomain.mul OrdCommDomain.two p) OrdCommDomain.one) :
    biasSign p = OrdCommDomain.one := by
  letI := OrdCommDomain.decLe (K := K)
  unfold biasSign
  have hnot := OrdCommDomain.not_le_of_lt hp
  simp only [hnot, ↓reduceIte]

theorem biasSign_gt_half {p : K}
    (hp : OrdCommDomain.lt OrdCommDomain.one (OrdCommDomain.mul OrdCommDomain.two p)) :
    biasSign p = OrdCommDomain.neg OrdCommDomain.one := by
  letI := OrdCommDomain.decLe (K := K)
  unfold biasSign
  have hle := OrdCommDomain.le_of_lt hp
  simp only [hle, ↓reduceIte]

/-- Lemma 3 (strict frequency sign per bias side): `p < 1/2` emits strictly positive
    frequencies `s_p k x > 0`, while `p > 1/2` emits strictly negative frequencies `s_p k x < 0`. -/
theorem bias_freq_pos_of_lt_half {p k x : K}
    (hp : OrdCommDomain.lt (OrdCommDomain.mul OrdCommDomain.two p) OrdCommDomain.one)
    (hk : OrdCommDomain.lt OrdCommDomain.zero k)
    (hx : OrdCommDomain.lt OrdCommDomain.zero x) :
    OrdCommDomain.lt OrdCommDomain.zero
      (OrdCommDomain.mul (OrdCommDomain.mul (biasSign p) k) x) := by
  rw [biasSign_lt_half hp, OrdCommDomain.one_mul]
  exact OrdCommDomain.mul_pos hk hx

theorem bias_freq_neg_of_gt_half {p k x : K}
    (hp : OrdCommDomain.lt OrdCommDomain.one (OrdCommDomain.mul OrdCommDomain.two p))
    (hk : OrdCommDomain.lt OrdCommDomain.zero k)
    (hx : OrdCommDomain.lt OrdCommDomain.zero x) :
    OrdCommDomain.lt
      (OrdCommDomain.mul (OrdCommDomain.mul (biasSign p) k) x)
      OrdCommDomain.zero := by
  rw [biasSign_gt_half hp, OrdCommDomain.neg_mul, OrdCommDomain.one_mul, OrdCommDomain.neg_mul]
  have hpos : OrdCommDomain.lt OrdCommDomain.zero (OrdCommDomain.mul k x) :=
    OrdCommDomain.mul_pos hk hx
  have h := OrdCommDomain.sub_pos hpos
  rw [OrdCommDomain.sub_zero] at h
  have hlt : OrdCommDomain.lt (OrdCommDomain.neg (OrdCommDomain.mul k x)) OrdCommDomain.zero := by
    rw [OrdCommDomain.lt_iff_le_not_le]
    refine ⟨?_, ?_⟩
    · have h1 := OrdCommDomain.neg_le_neg (OrdCommDomain.le_of_lt hpos)
      rw [OrdCommDomain.neg_zero] at h1
      exact h1
    · intro h0
      have h1 := OrdCommDomain.neg_le_neg h0
      rw [OrdCommDomain.neg_neg, OrdCommDomain.neg_zero] at h1
      exact OrdCommDomain.not_le_of_lt hpos h1
  exact hlt

/-- Lemma 3 (exact side separation): for non-fair biases `2 p ≠ 1`, `2 p' ≠ 1` and
    positive `k, k', x, x'`, frequency equality `s_p k x = s_{p'} k' x'` implies `s_p = s_{p'}`. -/
theorem bias_side_separation {p p' k k' x x' : K}
    (hp : OrdCommDomain.mul OrdCommDomain.two p ≠ OrdCommDomain.one)
    (hp' : OrdCommDomain.mul OrdCommDomain.two p' ≠ OrdCommDomain.one)
    (hk : OrdCommDomain.lt OrdCommDomain.zero k)
    (hk' : OrdCommDomain.lt OrdCommDomain.zero k')
    (hx : OrdCommDomain.lt OrdCommDomain.zero x)
    (hx' : OrdCommDomain.lt OrdCommDomain.zero x')
    (heq : OrdCommDomain.mul (OrdCommDomain.mul (biasSign p) k) x =
           OrdCommDomain.mul (OrdCommDomain.mul (biasSign p') k') x') :
    biasSign p = biasSign p' := by
  have splitSide : ∀ q : K, OrdCommDomain.mul OrdCommDomain.two q ≠ OrdCommDomain.one →
      OrdCommDomain.lt (OrdCommDomain.mul OrdCommDomain.two q) OrdCommDomain.one ∨
      OrdCommDomain.lt OrdCommDomain.one (OrdCommDomain.mul OrdCommDomain.two q) := by
    intro q hq
    cases OrdCommDomain.le_total (OrdCommDomain.mul OrdCommDomain.two q) OrdCommDomain.one with
    | inl hle =>
      left
      rw [OrdCommDomain.lt_iff_le_not_le]
      exact ⟨hle, fun hge => hq (OrdCommDomain.le_antisymm hle hge)⟩
    | inr hge =>
      right
      rw [OrdCommDomain.lt_iff_le_not_le]
      exact ⟨hge, fun hle => hq (OrdCommDomain.le_antisymm hle hge)⟩
  cases splitSide p hp with
  | inl hlt =>
    cases splitSide p' hp' with
    | inl hlt' => rw [biasSign_lt_half hlt, biasSign_lt_half hlt']
    | inr hgt' =>
      exfalso
      have hpos := bias_freq_pos_of_lt_half hlt hk hx
      have hneg := bias_freq_neg_of_gt_half hgt' hk' hx'
      rw [heq] at hpos
      exact OrdCommDomain.lt_irrefl _ (OrdCommDomain.lt_trans hpos hneg)
  | inr hgt =>
    cases splitSide p' hp' with
    | inl hlt' =>
      exfalso
      have hneg := bias_freq_neg_of_gt_half hgt hk hx
      have hpos := bias_freq_pos_of_lt_half hlt' hk' hx'
      rw [heq] at hneg
      exact OrdCommDomain.lt_irrefl _ (OrdCommDomain.lt_trans hpos hneg)
    | inr hgt' => rw [biasSign_gt_half hgt, biasSign_gt_half hgt']

end Lemma3

/-- Exact `Rat` collision formula `k = l * x / (X - x)` for `x < X`. -/
theorem collision_exact_solution_rat {x X l k : Rat} (hxX : x < X)
    (hcoll : k * X = (k + l) * x) :
    k = l * x / (X - x) := by
  have hgap : (0 : Rat) < X - x := by
    rw [rat_sub_eq_domain_sub]
    exact OrdCommDomain.sub_pos (K := Rat) hxX
  have hne : X - x ≠ 0 := fun h => by
    rw [h] at hgap
    exact (by decide : ¬ ((0 : Rat) < 0)) hgap
  have heq : k * (X - x) = l * x := by
    have h1 : OrdCommDomain.mul k (OrdCommDomain.sub X x) =
        OrdCommDomain.sub (OrdCommDomain.mul k X) (OrdCommDomain.mul k x) :=
      OrdCommDomain.mul_sub (K := Rat) k X x
    have h2 : (k + l) * x = k * x + l * x :=
      OrdCommDomain.right_distrib (K := Rat) k l x
    have h3 : OrdCommDomain.sub (l * x + k * x) (k * x) = l * x :=
      OrdCommDomain.add_sub_cancel (K := Rat) (l * x) (k * x)
    calc k * (X - x)
      _ = OrdCommDomain.mul k (OrdCommDomain.sub X x) := by rw [rat_sub_eq_domain_sub]; rfl
      _ = OrdCommDomain.sub (k * X) (k * x) := h1
      _ = OrdCommDomain.sub ((k + l) * x) (k * x) := by rw [hcoll]
      _ = OrdCommDomain.sub (k * x + l * x) (k * x) := by rw [h2]
      _ = OrdCommDomain.sub (l * x + k * x) (k * x) := by rw [Rat.add_comm]
      _ = l * x := h3
  have h := congrArg (· * (X - x)⁻¹) heq
  rw [Rat.mul_assoc, Rat.mul_inv_cancel (X - x) hne, Rat.mul_one, ← Rat.div_def] at h
  exact h

/-- Number of integers in `[a, a + L)` divisible by `d`. -/
def countDvd (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, d => countDvd a L d + (if (a + L) % d = 0 then 1 else 0)

/-- Number of integers in `[a, a + L)` NOT divisible by `d`. -/
def countNotDvd (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, d => countNotDvd a L d + (if (a + L) % d = 0 then 0 else 1)

theorem countDvd_add_countNotDvd (a L d : Nat) :
    countDvd a L d + countNotDvd a L d = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [countDvd, countNotDvd]
    split <;> omega

theorem countDvd_add_split (a L₁ L₂ d : Nat) :
    countDvd a (L₁ + L₂) d = countDvd a L₁ d + countDvd (a + L₁) L₂ d := by
  induction L₂ with
  | zero => simp [countDvd]
  | succ L₂ ih =>
    have h1 : L₁ + (L₂ + 1) = (L₁ + L₂) + 1 := by omega
    rw [h1]
    simp only [countDvd]
    rw [ih]
    have h2 : a + (L₁ + L₂) = (a + L₁) + L₂ := by omega
    rw [h2]
    omega

/-- In any two consecutive naturals, at least one is not divisible by `d ≥ 2`. -/
theorem not_both_mod_zero {n d : Nat} (hd : 2 ≤ d) :
    n % d ≠ 0 ∨ (n + 1) % d ≠ 0 := by
  by_cases h1 : n % d = 0
  · right
    have hmod : (n + 1) % d = 1 := by
      rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · left; exact h1

/-- Lemma 3 (strong `L / 2` bound): for any `d ≥ 2`, at least `L / 2` integers in any
    interval `[a, a + L)` of `L` consecutive integers are not divisible by `d`. -/
theorem countNotDvd_ge_half (a L d : Nat) (hd : 2 ≤ d) :
    L / 2 ≤ countNotDvd a L d := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 => simp [countNotDvd]
    | 1 => simp [countNotDvd]
    | L' + 2 =>
      have hprev := ih L' (by omega)
      simp only [countNotDvd]
      have hnb := not_both_mod_zero (n := a + L') hd
      have hstep : a + (L' + 1) = a + L' + 1 := by omega
      rw [hstep]
      cases hnb with
      | inl h0 =>
        simp only [h0, ↓reduceIte]
        split <;> omega
      | inr h1 =>
        simp only [h1, ↓reduceIte]
        split <;> omega

/-- At most one multiple of `d ≥ 1` can lie inside any block of length `L ≤ d`. -/
theorem countDvd_le_one_of_le (a L d : Nat) (_hd : 1 ≤ d) (hL : L ≤ d) :
    countDvd a L d ≤ 1 := by
  suffices h : ∀ k ≤ L, countDvd a k d = 0 ∨
      (countDvd a k d = 1 ∧ ∃ j < k, (a + j) % d = 0) by
    cases h L (Nat.le_refl L) with
    | inl h0 => omega
    | inr h1 => omega
  intro k hk
  induction k with
  | zero => left; rfl
  | succ k ih =>
    cases ih (by omega) with
    | inl h0 =>
      simp only [countDvd, h0]
      by_cases hm : (a + k) % d = 0
      · right
        simp only [hm, ↓reduceIte]
        exact ⟨trivial, k, by omega, hm⟩
      · left
        simp only [hm, ↓reduceIte]
    | inr h1 =>
      rcases h1 with ⟨hc, j, hjk, hjm⟩
      right
      have hnotm : (a + k) % d ≠ 0 := by
        intro hkm
        have hdj : d ∣ (a + j) := Nat.dvd_of_mod_eq_zero hjm
        have hdk : d ∣ (a + k) := Nat.dvd_of_mod_eq_zero hkm
        have hdiff : d ∣ ((a + k) - (a + j)) := Nat.dvd_sub hdk hdj
        have hsub : (a + k) - (a + j) = k - j := by omega
        rw [hsub] at hdiff
        have hpos : 0 < k - j := by omega
        have hle : d ≤ k - j := Nat.le_of_dvd hpos hdiff
        omega
      simp only [countDvd, hc, hnotm, ↓reduceIte]
      exact ⟨trivial, j, by omega, hjm⟩

/-- Sharp `d`-dependent multiple count bound: `countDvd a L d ≤ (L + d - 1) / d` for `d ≥ 1`. -/
theorem countDvd_le_ceil (a L d : Nat) (hd : 1 ≤ d) :
    countDvd a L d ≤ (L + d - 1) / d := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    by_cases hle : L ≤ d
    · cases L with
      | zero => simp [countDvd]
      | succ L' =>
        have h1 := countDvd_le_one_of_le a (L' + 1) d hd hle
        have h2 : 1 ≤ (L' + 1 + d - 1) / d := by
          have : d ≤ L' + 1 + d - 1 := by omega
          exact Nat.div_pos this (by omega)
        omega
    · have hgt : d < L := by omega
      have hsplit : L = d + (L - d) := by omega
      rw [hsplit, countDvd_add_split]
      have hfirst : countDvd a d d ≤ 1 := countDvd_le_one_of_le a d d hd (Nat.le_refl d)
      have hrest : countDvd (a + d) (L - d) d ≤ (L - d + d - 1) / d :=
        ih (L - d) (by omega) (a + d)
      have hdiv : (d + (L - d) + d - 1) / d = (L - d + d - 1) / d + 1 := by
        have heq : d + (L - d) + d - 1 = (L - d + d - 1) + d := by omega
        rw [heq, Nat.add_div_right _ (by omega)]
      rw [hdiv]
      omega

/-- Lemma 3 (forbidden-multiples `L / 3` counting bound, exact `Nat` theorem):
    in any interval of `L ≥ 4` consecutive integers, for any `d ≥ 2`, the number of integers
    not divisible by `d` is at least `L / 3` (and in fact satisfies `3 * countNotDvd ≥ L`). -/
theorem countNotDvd_ge_third (a L d : Nat) (hL : 4 ≤ L) (hd : 2 ≤ d) :
    L / 3 ≤ countNotDvd a L d ∧ L ≤ 3 * countNotDvd a L d := by
  have hhalf := countNotDvd_ge_half a L d hd
  constructor <;> omega

-- ============================================================================
-- Section 3: Lemma 4 (`gap`) — Min-Cap Submultiplicativity & Capped Heights
-- ============================================================================

section Lemma4
variable {G K : Type} [AddCommGrp G] [OrdCommDomain K]

/-- Lemma 4 (min-cap subadditivity): for any nonnegative `u, v, R ≥ 0`,
    `min (u + v) R ≤ min u R + min v R`. -/
theorem min_add_cap_le {u v R : K}
    (hu : OrdCommDomain.le OrdCommDomain.zero u)
    (hv : OrdCommDomain.le OrdCommDomain.zero v)
    (hR : OrdCommDomain.le OrdCommDomain.zero R) :
    OrdCommDomain.le
      (OrdCommDomain.minVal (OrdCommDomain.add u v) R)
      (OrdCommDomain.add (OrdCommDomain.minVal u R) (OrdCommDomain.minVal v R)) := by
  letI := OrdCommDomain.decLe (K := K)
  have hmin_eq : ∀ x y : K,
      OrdCommDomain.minVal x y = if OrdCommDomain.le x y then x else y := fun _ _ => rfl
  by_cases huR : OrdCommDomain.le u R <;> by_cases hvR : OrdCommDomain.le v R
  · rw [hmin_eq u R, hmin_eq v R]
    simp only [huR, hvR, ↓reduceIte]
    exact OrdCommDomain.minVal_le_left (OrdCommDomain.add u v) R
  · rw [hmin_eq u R, hmin_eq v R]
    simp only [huR, hvR, ↓reduceIte]
    have h1 : OrdCommDomain.le R (OrdCommDomain.add u R) := by
      have h0 := OrdCommDomain.add_le_add_right hu R
      rw [OrdCommDomain.zero_add] at h0
      exact h0
    exact OrdCommDomain.le_trans (OrdCommDomain.minVal_le_right (OrdCommDomain.add u v) R) h1
  · rw [hmin_eq u R, hmin_eq v R]
    simp only [huR, hvR, ↓reduceIte]
    have h1 : OrdCommDomain.le R (OrdCommDomain.add R v) := by
      have h0 := OrdCommDomain.add_le_add_left R hv
      rw [OrdCommDomain.add_zero] at h0
      exact h0
    exact OrdCommDomain.le_trans (OrdCommDomain.minVal_le_right (OrdCommDomain.add u v) R) h1
  · rw [hmin_eq u R, hmin_eq v R]
    simp only [huR, hvR, ↓reduceIte]
    have h1 : OrdCommDomain.le R (OrdCommDomain.add R R) := by
      have h0 := OrdCommDomain.add_le_add_left R hR
      rw [OrdCommDomain.add_zero] at h0
      exact h0
    exact OrdCommDomain.le_trans (OrdCommDomain.minVal_le_right (OrdCommDomain.add u v) R) h1

/-- Symmetric subadditive height function `h : G → K` (`h ≥ 0`, `h(0) = 0`, `h(-t) = h(t)`,
    `h(t + u) ≤ h(t) + h(u)`), abstracting the `ℓ¹`-coordinate height on a finitely generated group. -/
structure SymSubaddHeight (G K : Type) [AddCommGrp G] [OrdCommDomain K] where
  h : G → K
  nonneg : ∀ t : G, OrdCommDomain.le OrdCommDomain.zero (h t)
  at_zero : h AddCommGrp.zero = OrdCommDomain.zero
  symm : ∀ t : G, h (AddCommGrp.neg t) = h t
  subadd : ∀ t u : G,
    OrdCommDomain.le (h (AddCommGrp.add t u)) (OrdCommDomain.add (h t) (h u))

/-- Concrete witness: `|n|` on `Int → Int`. -/
def intAbsHeight : SymSubaddHeight Int Int where
  h := fun n => (Int.natAbs n : Int)
  nonneg := fun n => by
    show (0 : Int) ≤ (Int.natAbs n : Int)
    omega
  at_zero := rfl
  symm := fun n => by show (Int.natAbs (-n) : Int) = (Int.natAbs n : Int); rw [Int.natAbs_neg]
  subadd := fun t u => by
    show (Int.natAbs (t + u) : Int) ≤ (Int.natAbs t : Int) + (Int.natAbs u : Int)
    have := Int.natAbs_add_le t u
    omega

/-- Non-vacuity witness theorem for `SymSubaddHeight`. -/
theorem symSubaddHeight_exists_nontrivial :
    ∃ H : SymSubaddHeight Int Int, H.h (-3) = 3 ∧ H.h 3 = 3 :=
  ⟨intAbsHeight, by decide, by decide⟩

/-- Capping a symmetric subadditive height at slope `s ≥ 0` and cap `R ≥ 0` produces
    another symmetric subadditive height `t ↦ min (s * h(t)) R`. -/
def capHeight (H : SymSubaddHeight G K) (s R : K)
    (hs : OrdCommDomain.le OrdCommDomain.zero s)
    (hR : OrdCommDomain.le OrdCommDomain.zero R) : SymSubaddHeight G K where
  h := fun t => OrdCommDomain.minVal (OrdCommDomain.mul s (H.h t)) R
  nonneg := fun t =>
    OrdCommDomain.le_minVal (OrdCommDomain.mul_nonneg hs (H.nonneg t)) hR
  at_zero := by
    letI := OrdCommDomain.decLe (K := K)
    rw [H.at_zero, OrdCommDomain.mul_zero]
    unfold OrdCommDomain.minVal
    simp only [hR, ↓reduceIte]
  symm := fun t => by rw [H.symm]
  subadd := fun t u => by
    have hmul : OrdCommDomain.le
        (OrdCommDomain.mul s (H.h (AddCommGrp.add t u)))
        (OrdCommDomain.add (OrdCommDomain.mul s (H.h t)) (OrdCommDomain.mul s (H.h u))) := by
      rw [← OrdCommDomain.left_distrib]
      exact OrdCommDomain.mul_le_mul_of_nonneg_left (H.subadd t u) hs
    have hmono : OrdCommDomain.le
        (OrdCommDomain.minVal (OrdCommDomain.mul s (H.h (AddCommGrp.add t u))) R)
        (OrdCommDomain.minVal
          (OrdCommDomain.add (OrdCommDomain.mul s (H.h t)) (OrdCommDomain.mul s (H.h u))) R) :=
      OrdCommDomain.minVal_mono hmul (OrdCommDomain.le_refl R)
    exact OrdCommDomain.le_trans hmono
      (min_add_cap_le (OrdCommDomain.mul_nonneg hs (H.nonneg t))
        (OrdCommDomain.mul_nonneg hs (H.nonneg u)) hR)

/-- Order-preserving exponential homomorphism `E : A → K` (`E(0) = 1`, `E(a + b) = E(a) E(b)`,
    `a ≤ b → E(a) ≤ E(b)`), abstracting `exp` on exponents. -/
structure ExpHom (A K : Type) [OrdCommDomain A] [OrdCommDomain K] where
  exp : A → K
  exp_zero : exp OrdCommDomain.zero = OrdCommDomain.one
  exp_add : ∀ a b : A, exp (OrdCommDomain.add a b) = OrdCommDomain.mul (exp a) (exp b)
  exp_mono : ∀ {a b : A}, OrdCommDomain.le a b → OrdCommDomain.le (exp a) (exp b)

/-- Concrete nontrivial witness: `n ↦ 2^n` as an `ExpHom Int Rat`. -/
def pow2Rat (n : Int) : Rat :=
  if 0 ≤ n then (2 : Rat) ^ n.toNat else ((2 : Rat) ^ (-n).toNat)⁻¹

private theorem pow2_nat_pos (k : Nat) : (0 : Rat) < (2 : Rat) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_lt_mul_of_pos_right ih (by decide : (0 : Rat) < 2) |> fun h => by
      rw [Rat.zero_mul] at h; exact h

private theorem pow2_nat_ne_zero (k : Nat) : (2 : Rat) ^ k ≠ 0 := by
  intro h
  have hpos := pow2_nat_pos k
  rw [h] at hpos
  exact (by decide : ¬ ((0 : Rat) < 0)) hpos

private theorem pow2_nat_add (m n : Nat) :
    (2 : Rat) ^ (m + n) = (2 : Rat) ^ m * (2 : Rat) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem pow2_nat_mono {m n : Nat} (h : m ≤ n) :
    (2 : Rat) ^ m ≤ (2 : Rat) ^ n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, pow2_nat_add]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (n - m) := by
    induction (n - m) with
    | zero => decide
    | succ k ih =>
      rw [Rat.pow_succ]
      have h2 : (1 : Rat) * 2 ≤ (2 : Rat) ^ k * 2 :=
        Rat.mul_le_mul_of_nonneg_right ih (by decide : (0 : Rat) ≤ 2)
      rw [Rat.one_mul] at h2
      exact Rat.le_trans (by decide : (1 : Rat) ≤ 2) h2
  have hmul := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (pow2_nat_pos m))
  rw [Rat.mul_one] at hmul
  exact hmul

private theorem rat_inv_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * b⁻¹ = (a * b)⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha,
        Rat.one_mul, Rat.mul_zero] at h1
    exact hb h1
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹)
      _ = (a * a⁻¹) * (b * b⁻¹) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc b a⁻¹, Rat.mul_comm b a⁻¹,
                Rat.mul_assoc a⁻¹, ← Rat.mul_assoc]
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb]
      _ = 1 := Rat.one_mul 1
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.mul_comm (a * b)⁻¹ (a * b),
      Rat.mul_inv_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2

private theorem rat_pow_cancel_pos (m k : Nat) :
    (2 : Rat) ^ (m + k) * ((2 : Rat) ^ k)⁻¹ = (2 : Rat) ^ m := by
  rw [pow2_nat_add, Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2_nat_ne_zero k), Rat.mul_one]

private theorem rat_pow_cancel_neg (m k : Nat) :
    (2 : Rat) ^ m * ((2 : Rat) ^ (m + k))⁻¹ = ((2 : Rat) ^ k)⁻¹ := by
  rw [pow2_nat_add, ← rat_inv_mul_inv (pow2_nat_ne_zero m) (pow2_nat_ne_zero k),
      ← Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2_nat_ne_zero m), Rat.one_mul]

theorem pow2Rat_add (a b : Int) : pow2Rat (a + b) = pow2Rat a * pow2Rat b := by
  unfold pow2Rat
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    simp only [hab, ha, hb, ↓reduceIte]
    have hnat : (a + b).toNat = a.toNat + b.toNat := by omega
    rw [hnat, pow2_nat_add]
  · simp only [ha, hb, ↓reduceIte]
    by_cases hab : 0 ≤ a + b
    · simp only [hab, ↓reduceIte]
      have hnat : a.toNat = (a + b).toNat + (-b).toNat := by omega
      rw [hnat, rat_pow_cancel_pos]
    · simp only [hab, ↓reduceIte]
      have hnat : (-b).toNat = a.toNat + (-(a + b)).toNat := by omega
      rw [hnat, rat_pow_cancel_neg]
  · simp only [ha, hb, ↓reduceIte]
    rw [Rat.mul_comm]
    by_cases hab : 0 ≤ a + b
    · simp only [hab, ↓reduceIte]
      have hnat : b.toNat = (a + b).toNat + (-a).toNat := by omega
      rw [hnat, rat_pow_cancel_pos]
    · simp only [hab, ↓reduceIte]
      have hnat : (-a).toNat = b.toNat + (-(a + b)).toNat := by omega
      rw [hnat, rat_pow_cancel_neg]
  · have hab : ¬ (0 ≤ a + b) := by omega
    simp only [hab, ha, hb, ↓reduceIte]
    have hnat : (-(a + b)).toNat = (-a).toNat + (-b).toNat := by omega
    rw [hnat, pow2_nat_add, rat_inv_mul_inv (pow2_nat_ne_zero _) (pow2_nat_ne_zero _)]

private theorem rat_inv_le_inv {a b : Rat} (ha : (0 : Rat) < a) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have hb : (0 : Rat) < b := OrdCommDomain.lt_of_lt_of_le (K := Rat) ha hab
  have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; exact (by decide : ¬ ((0 : Rat) < 0)) ha
  have hb_ne : b ≠ 0 := fun h => by rw [h] at hb; exact (by decide : ¬ ((0 : Rat) < 0)) hb
  have h1 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (rat_inv_pos ha))
  rw [Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha_ne] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (rat_inv_pos hb))
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb_ne, Rat.mul_one] at h2
  exact h2

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel 1 (by decide)
  rw [Rat.one_mul] at h
  exact h

theorem pow2Rat_mono {a b : Int} (h : a ≤ b) : pow2Rat a ≤ pow2Rat b := by
  unfold pow2Rat
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by omega
    simp only [ha, hb, ↓reduceIte]
    exact pow2_nat_mono (by omega)
  · simp only [ha, ↓reduceIte]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
      have h1 : ((2 : Rat) ^ (-a).toNat)⁻¹ ≤ 1 := by
        have hge : (1 : Rat) ≤ (2 : Rat) ^ (-a).toNat := by
          have := pow2_nat_mono (Nat.zero_le (-a).toNat)
          simpa using this
        have hinv := rat_inv_le_inv (by decide : (0 : Rat) < 1) hge
        rw [rat_inv_one] at hinv
        exact hinv
      have h2 : (1 : Rat) ≤ (2 : Rat) ^ b.toNat := by
        have := pow2_nat_mono (Nat.zero_le b.toNat)
        simpa using this
      exact Rat.le_trans h1 h2
    · simp only [hb, ↓reduceIte]
      exact rat_inv_le_inv (pow2_nat_pos _) (pow2_nat_mono (by omega))

/-- Nontrivial exponential homomorphism witness `n ↦ 2^n` from `Int` to `Rat`. -/
def pow2ExpHom : ExpHom Int Rat where
  exp := pow2Rat
  exp_zero := by decide
  exp_add := pow2Rat_add
  exp_mono := pow2Rat_mono

/-- Non-vacuity witness theorem for `ExpHom`. -/
theorem expHom_exists_nontrivial :
    ∃ E : ExpHom Int Rat, E.exp 1 = 2 ∧ E.exp (-1) = (2 : Rat)⁻¹ := by
  refine ⟨pow2ExpHom, by decide, ?_⟩
  simp [pow2ExpHom, pow2Rat]

/-- Lemma 4 (capped height weight is symmetric and submultiplicative):
    for any symmetric subadditive height `H`, slope `s ≥ 0`, cap `R ≥ 0`, and order-preserving
    exponential `E`, the weight `w(t) = E(min(s · h(t), R))` is a `SymSubmultWeight`. -/
def expCapHeightWeight {A : Type} [OrdCommDomain A]
    (H : SymSubaddHeight G A) (E : ExpHom A K) (s R : A)
    (hs : OrdCommDomain.le OrdCommDomain.zero s)
    (hR : OrdCommDomain.le OrdCommDomain.zero R) : SymSubmultWeight G K :=
  let cH := capHeight H s R hs hR
  { val := fun t => E.exp (cH.h t)
    one_le := fun t => by
      rw [← E.exp_zero]
      exact E.exp_mono (cH.nonneg t)
    at_zero := by
      rw [cH.at_zero, E.exp_zero]
    symm := fun t => by
      rw [cH.symm]
    submult := fun t u => by
      rw [← E.exp_add]
      exact E.exp_mono (cH.subadd t u) }

/-- Section 5 (full-cap excess lower bound, `main.tex` line 341):
    if `a + gap ≤ s * hX` and `0 ≤ k`, then
    `min (gap * k) (R - a * k) ≤ min (s * (k * hX)) R - a * k`. -/
theorem full_cap_excess_lower_bound {s k hX R a gap : K}
    (hk : OrdCommDomain.le OrdCommDomain.zero k)
    (hgap : OrdCommDomain.le (OrdCommDomain.add a gap) (OrdCommDomain.mul s hX)) :
    OrdCommDomain.le
      (OrdCommDomain.minVal (OrdCommDomain.mul gap k)
        (OrdCommDomain.sub R (OrdCommDomain.mul a k)))
      (OrdCommDomain.sub
        (OrdCommDomain.minVal (OrdCommDomain.mul s (OrdCommDomain.mul k hX)) R)
        (OrdCommDomain.mul a k)) := by
  letI := OrdCommDomain.decLe (K := K)
  have hmin_eq :
      OrdCommDomain.minVal (OrdCommDomain.mul s (OrdCommDomain.mul k hX)) R =
      if OrdCommDomain.le (OrdCommDomain.mul s (OrdCommDomain.mul k hX)) R then
        OrdCommDomain.mul s (OrdCommDomain.mul k hX)
      else R := rfl
  rw [hmin_eq]
  by_cases hcap : OrdCommDomain.le (OrdCommDomain.mul s (OrdCommDomain.mul k hX)) R
  · simp only [hcap, ↓reduceIte]
    have hmul := OrdCommDomain.mul_le_mul_of_nonneg_right hgap hk
    rw [OrdCommDomain.right_distrib, OrdCommDomain.mul_assoc s hX k,
        OrdCommDomain.mul_comm hX k] at hmul
    have hsub : OrdCommDomain.le (OrdCommDomain.mul gap k)
        (OrdCommDomain.sub (OrdCommDomain.mul s (OrdCommDomain.mul k hX))
          (OrdCommDomain.mul a k)) := by
      have h1 := OrdCommDomain.add_le_add_right hmul (OrdCommDomain.neg (OrdCommDomain.mul a k))
      rw [OrdCommDomain.add_comm (OrdCommDomain.mul a k), OrdCommDomain.add_assoc,
          OrdCommDomain.add_neg_cancel, OrdCommDomain.add_zero] at h1
      exact h1
    exact OrdCommDomain.le_trans (OrdCommDomain.minVal_le_left _ _) hsub
  · simp only [hcap, ↓reduceIte]
    exact OrdCommDomain.minVal_le_right _ _

end Lemma4

-- ============================================================================
-- Section 4: Theorem 5 (`field`) — Lexicographic Box Closure & Volume Dominance
-- ============================================================================

/-- Coordinatewise vector addition on `ℤ^d`. -/
def vecAdd {d : Nat} (u w : Fin d → Int) : Fin d → Int := fun i => u i + w i

/-- Coordinatewise vector subtraction on `ℤ^d`. -/
def vecSub {d : Nat} (u w : Fin d → Int) : Fin d → Int := fun i => u i - w i

/-- Membership in the box `B_N = {0, ..., N - 1}^d`. -/
def inBox {d : Nat} (N : Nat) (v : Fin d → Int) : Prop :=
  ∀ i : Fin d, 0 ≤ v i ∧ v i < (N : Int)

/-- Interior of `B_N` at `ℓ∞`-distance at least `M` from every boundary face. -/
def inInterior {d : Nat} (N M : Nat) (v : Fin d → Int) : Prop :=
  ∀ i : Fin d, (M : Int) ≤ v i ∧ v i + (M : Int) < (N : Int)

/-- `ℓ∞`-distance bound `‖u - w‖_∞ ≤ M`. -/
def lInfLe {d : Nat} (M : Nat) (u w : Fin d → Int) : Prop :=
  ∀ i : Fin d, -(M : Int) ≤ u i - w i ∧ u i - w i ≤ (M : Int)

/-- Strict lexicographic order on `ℤ^d`. -/
def lexLt {d : Nat} (u w : Fin d → Int) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j.val < i.val → u j = w j) ∧ u i < w i

theorem lexLt_irrefl {d : Nat} (u : Fin d → Int) : ¬ lexLt u u := by
  rintro ⟨i, _, hlt⟩
  omega

theorem lexLt_trans {d : Nat} {u v w : Fin d → Int}
    (huv : lexLt u v) (hvw : lexLt v w) : lexLt u w := by
  rcases huv with ⟨i, hi_eq, hi_lt⟩
  rcases hvw with ⟨k, hk_eq, hk_lt⟩
  by_cases hik : i.val < k.val
  · refine ⟨i, ?_, ?_⟩
    · intro j hji
      rw [hi_eq j hji, hk_eq j (by omega)]
    · rw [← hk_eq i hik]
      exact hi_lt
  · by_cases hki : k.val < i.val
    · refine ⟨k, ?_, ?_⟩
      · intro j hjk
        rw [hi_eq j (by omega), hk_eq j hjk]
      · rw [hi_eq k hki]
        exact hk_lt
    · have heq : i = k := Fin.ext (by omega)
      subst heq
      refine ⟨i, ?_, by omega⟩
      intro j hji
      rw [hi_eq j hji, hk_eq j hji]

theorem lexLt_translate_iff {d : Nat} (v u w : Fin d → Int) :
    lexLt (vecAdd v u) (vecAdd v w) ↔ lexLt u w := by
  constructor
  · rintro ⟨i, heq, hlt⟩
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have := heq j hj
      simp only [vecAdd] at this
      omega
    · simp only [vecAdd] at hlt
      omega
  · rintro ⟨i, heq, hlt⟩
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      simp only [vecAdd, heq j hj]
    · simp only [vecAdd]
      omega

/-- Theorem 5 (interior stays inside the box under `‖s - s*‖_∞ ≤ M`). -/
theorem interior_shift_inBox {d N M : Nat} {v s sStar : Fin d → Int}
    (hv : inInterior N M v) (hdist : lInfLe M s sStar) :
    inBox N (vecSub (vecAdd v s) sStar) := by
  intro i
  have hvi := hv i
  have hdi := hdist i
  simp only [vecSub, vecAdd]
  omega

/-- Theorem 5 (lexicographic predecessor translation): `s <_{lex} s*` implies
    `v + s - s* <_{lex} v`. -/
theorem lexLt_shift_sub {d : Nat} {v s sStar : Fin d → Int}
    (hlex : lexLt s sStar) :
    lexLt (vecSub (vecAdd v s) sStar) v := by
  rcases hlex with ⟨i, heq, hlt⟩
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    simp only [vecSub, vecAdd, heq j hj]
    omega
  · simp only [vecSub, vecAdd]
    omega

/-- Theorem 5 (lexicographic interior closure in `{0, ..., N - 1}^d`):
    if `v` has distance `≥ M` from every face of `B_N` and `s <_{lex} s*` with
    `‖s - s*‖_∞ ≤ M`, then `v + s - s* ∈ B_N` and `v + s - s* <_{lex} v`. -/
theorem box_lex_interior_closure {d N M : Nat} {v s sStar : Fin d → Int}
    (hv : inInterior N M v) (hdist : lInfLe M s sStar) (hlex : lexLt s sStar) :
    inBox N (vecSub (vecAdd v s) sStar) ∧ lexLt (vecSub (vecAdd v s) sStar) v :=
  ⟨interior_shift_inBox hv hdist, lexLt_shift_sub hlex⟩

/-- Non-vacuity witness for `box_lex_interior_closure` in dimension `d = 2`. -/
theorem box_lex_interior_closure_witness :
    ∃ (v s sStar : Fin 2 → Int),
      inInterior 10 2 v ∧ lInfLe 2 s sStar ∧ lexLt s sStar := by
  refine ⟨fun _ => 4, fun _ => 0, fun i => if i.val = 0 then 0 else 1, ?_, ?_, ?_⟩
  · intro i; dsimp only; omega
  · intro i; dsimp only; split <;> omega
  · refine ⟨⟨1, by omega⟩, ?_, by decide⟩
    intro j hj
    have hj0 : j.val = 0 := by omega
    simp [hj0]

/-- Theorem 5 (field closure volume dominance, `main.tex` line 399):
    for any `d ≥ 1` and boundary constant `C`, `C * N^(d - 1) < N^d` for all `N ≥ C + 1`. -/
theorem field_closure_volume_beats_boundary (d C : Nat) (hd : 1 ≤ d) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → C * N ^ (d - 1) < N ^ d := by
  refine ⟨C + 1, ?_⟩
  intro N hN
  have hpow : N ^ d = N * N ^ (d - 1) := by
    have hd' : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hd']
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < N ^ (d - 1) := Nat.pow_pos (by omega)
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

/-- Theorem 5 (exact volume-beats-boundary box-packing contradiction, `main.tex` line 413):
    for any `r ≥ 1`, `d ≥ 1`, `C ≥ 0`, there exists an explicit threshold `N₀ = C * r^2 + 1`
    such that for all `N ≥ N₀` and any `M` with `M * r^2 ≥ N^d`,
    `M * (r - 1) + C * N^(d - 1) < M * r`. -/
theorem volume_beats_boundary_packing (r d C : Nat) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    ∃ N₀ : Nat, ∀ N M : Nat, N₀ ≤ N → N ^ d ≤ M * r ^ 2 →
      M * (r - 1) + C * N ^ (d - 1) < M * r := by
  refine ⟨C * r ^ 2 + 1, ?_⟩
  intro N M hN hpack
  have hr2_pos : 0 < r ^ 2 := by
    have : r ^ 2 = r * r := by rw [Nat.pow_two]
    rw [this]
    exact Nat.mul_pos (by omega) (by omega)
  have hpow_pos : 0 < N ^ (d - 1) := Nat.pow_pos (by omega)
  have hNd : N ^ d = N * N ^ (d - 1) := by
    have hd' : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hd']
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : (C * N ^ (d - 1)) * r ^ 2 < N ^ d := by
    have hrearr : (C * N ^ (d - 1)) * r ^ 2 = (C * r ^ 2) * N ^ (d - 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (N ^ (d - 1)) (r ^ 2), ← Nat.mul_assoc]
    rw [hrearr, hNd]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
  have h2 : (C * N ^ (d - 1)) * r ^ 2 < M * r ^ 2 := Nat.lt_of_lt_of_le h1 hpack
  have hCM : C * N ^ (d - 1) < M := Nat.lt_of_mul_lt_mul_right h2
  have hMr : M * r = M * (r - 1) + M := by
    have hr' : r = (r - 1) + 1 := by omega
    conv => lhs; rw [hr']
    rw [Nat.mul_add, Nat.mul_one]
  rw [hMr]
  omega

-- ============================================================================
-- Section 5: Theorem 7 (`mix`) — Fair-Coin Telescoping Characterization
-- ============================================================================

/-- Signed uniform-product multiplicity on a doubling orbit `y_k = 2^{-k} y_0`:
    `m(y_k) = a(y_k / 2) - a(y_k) = a(k + 1) - a(k)` (`main.tex` line 607). -/
def halvingMult (a : Int → Nat) (k : Int) : Int :=
  (a (k + 1) : Int) - (a k : Int)

/-- Theorem 7 (backward-difference tail characterization):
    `(a (k - 1) : Int) - (a k : Int) = 0` for all `k ≥ K₀` iff `a` is constant on `[K₀ - 1, ∞)`. -/
theorem fair_coin_diff_zero_iff_const (a : Int → Nat) (K₀ : Int) :
    (∀ k : Int, K₀ ≤ k → (a (k - 1) : Int) - (a k : Int) = 0) ↔
    (∀ k : Int, K₀ - 1 ≤ k → a k = a (K₀ - 1)) := by
  constructor
  · intro hdiff k hk
    have hstep : ∀ n : Nat, a (K₀ - 1 + (n : Int)) = a (K₀ - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hk' : K₀ ≤ K₀ - 1 + ((n + 1 : Nat) : Int) := by omega
        have hd := hdiff (K₀ - 1 + ((n + 1 : Nat) : Int)) hk'
        have hpred : K₀ - 1 + ((n + 1 : Nat) : Int) - 1 = K₀ - 1 + (n : Int) := by omega
        rw [hpred] at hd
        have heq : a (K₀ - 1 + ((n + 1 : Nat) : Int)) = a (K₀ - 1 + (n : Int)) := by omega
        exact heq.trans ih
    have hk_eq : k = K₀ - 1 + ((k - (K₀ - 1)).toNat : Int) := by omega
    rw [hk_eq]
    exact hstep (k - (K₀ - 1)).toNat
  · intro hconst k hk
    have h1 := hconst (k - 1) (by omega)
    have h2 := hconst k (by omega)
    rw [h1, h2]
    omega

/-- Theorem 7 (pairwise constant tail corollary):
    vanishing differences for `k ≥ K₀` implies `a j = a k` for all `j, k ≥ K₀`. -/
theorem fair_coin_tail_constant (a : Int → Nat) (K₀ : Int)
    (hdiff : ∀ k : Int, K₀ ≤ k → (a (k - 1) : Int) - (a k : Int) = 0) :
    ∀ j k : Int, K₀ ≤ j → K₀ ≤ k → a j = a k := by
  have hconst := (fair_coin_diff_zero_iff_const a K₀).mp hdiff
  intro j k hj hk
  rw [hconst j (by omega), hconst k (by omega)]

/-- Theorem 7 (forward-difference / `halvingMult` tail characterization):
    `halvingMult a k = 0` for all `k ≥ K₀` iff `a k = a K₀` for all `k ≥ K₀`. -/
theorem fair_coin_halving_tail_iff (a : Int → Nat) (K₀ : Int) :
    (∀ k : Int, K₀ ≤ k → halvingMult a k = 0) ↔
    (∀ k : Int, K₀ ≤ k → a k = a K₀) := by
  have hshift := fair_coin_diff_zero_iff_const a (K₀ + 1)
  have hK : K₀ + 1 - 1 = K₀ := by omega
  rw [hK] at hshift
  constructor
  · intro hm
    apply hshift.mp
    intro k hk
    have h := hm (k - 1) (by omega)
    unfold halvingMult at h
    have hkp : k - 1 + 1 = k := by omega
    rw [hkp] at h
    omega
  · intro hconst k hk
    unfold halvingMult
    have h1 := hconst (k + 1) (by omega)
    have h2 := hconst k hk
    rw [h1, h2]
    omega

/-- Partial sum of `halvingMult a` along `n` consecutive doubling steps starting at `K`. -/
def halvingMultSum (a : Int → Nat) (K : Int) : Nat → Int
  | 0 => 0
  | n + 1 => halvingMultSum a K n + halvingMult a (K + (n : Int))

/-- Theorem 7 (exact telescoping sum identity on a doubling orbit):
    `∑_{i=0}^{n-1} halvingMult a (K + i) = a(K + n) - a(K)`. -/
theorem halvingMult_telescoping_sum (a : Int → Nat) (K : Int) (n : Nat) :
    halvingMultSum a K n = (a (K + (n : Int)) : Int) - (a K : Int) := by
  induction n with
  | zero => simp [halvingMultSum]
  | succ n ih =>
    simp only [halvingMultSum, halvingMult, ih]
    have hstep : K + (n : Int) + 1 = K + ((n + 1 : Nat) : Int) := by omega
    rw [hstep]
    omega

/-- Theorem 7 (dyadic-tail dichotomy on an orbit bounded at the large end):
    if `a k = 0` for all `k < K_min`, then `halvingMult a` vanishes outside `[K_min - 1, K₀)`
    iff `a` is constant (`a k = a K₀`) on `[K₀, ∞)`. -/
theorem fair_coin_finite_support_iff_dyadic_tail (a : Int → Nat) (K_min K₀ : Int)
    (hzero : ∀ k : Int, k < K_min → a k = 0) :
    (∀ k : Int, (k < K_min - 1 ∨ K₀ ≤ k) → halvingMult a k = 0) ↔
    (∀ k : Int, K₀ ≤ k → a k = a K₀) := by
  constructor
  · intro hsupp
    exact (fair_coin_halving_tail_iff a K₀).mp (fun k hk => hsupp k (Or.inr hk))
  · intro hconst k hk
    cases hk with
    | inl hlo =>
      unfold halvingMult
      rw [hzero (k + 1) (by omega), hzero k (by omega)]
      decide
    | inr hhi =>
      exact (fair_coin_halving_tail_iff a K₀).mpr hconst k hhi

end ArbitraryBiasCore1351
