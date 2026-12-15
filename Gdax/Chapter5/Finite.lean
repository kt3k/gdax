import Gdax.Chapter5.AbsoluteValue

/-! # Chapter 5, §8. Finite sums and products

Functions are extended to all indices. Only their values on the indicated
interval are used, and uniqueness is pointwise on that interval. -/

namespace Gdax.Complex
open Peano

variable {N : Type} [Peano N] {i j n : N}

theorem le_refl (n : N) : n ≤ n := Or.inr rfl

theorem le_antisymm (h : i ≤ j) (k : j ≤ i) : i = j := by
  rcases h with l | e
  · exact False.elim (lt_irrefl i (theorem_16 (.inr ⟨l, k⟩)))
  · exact e

theorem le_step (h : i ≤ n + 1) : i ≤ n ∨ i = n + 1 := by
  rcases h with l | e
  · exact Or.inl (theorem_26 l)
  · exact Or.inr e

theorem before (h : i ≤ n) : i < n + 1 :=
  theorem_16 (.inl ⟨h, theorem_18 n 1⟩)

theorem not_last (h : i ≤ n) : i ≠ n + 1 :=
  fun e => (theorem_10 _ _).2.2.1 e (before h)

theorem next_le (h : i ≤ n) : i + 1 ≤ n + 1 :=
  theorem_23 h (le_refl 1)

def Prefix (op : Complex N → Complex N → Complex N) (f : N → Complex N)
    (n : N) (g : N → Complex N) : Prop :=
  g 1 = f 1 ∧ ∀ i, i < n → g (i + 1) = op (g i) (f (i + 1))

variable (op : Complex N → Complex N → Complex N) (f : N → Complex N)

private theorem exists_prefix : ∀ n, ∃ g, Prefix op f n g := by
  classical
  apply induct
  · refine ⟨f, rfl, ?_⟩
    intro i h
    exact False.elim (lt_irrefl i (theorem_16 (.inr ⟨h, theorem_24 i⟩)))
  · intro n ih
    rw [← add_one]
    obtain ⟨g, h, k⟩ := ih
    let G := fun i => if i = n + 1 then op (g n) (f (n + 1)) else g i
    have same {i} (l : i ≤ n) : G i = g i := if_neg (not_last l)
    refine ⟨G, (same (theorem_24 n)).trans h, ?_⟩
    intro i l
    rw [same (theorem_26 l)]
    rcases theorem_26 l with p | e
    · rw [same (theorem_25 p), k i p]
    · rw [e]; exact if_pos rfl

theorem agree {g h : N → Complex N} (p : Prefix op f n g) (q : Prefix op f n h) :
    ∀ i, i ≤ n → g i = h i := by
  apply induct
  · exact fun _ => p.1.trans q.1.symm
  · intro i ih
    rw [← add_one]
    intro l
    have m := theorem_16 (Or.inr ⟨theorem_18 i 1, l⟩)
    rw [p.2 i m, q.2 i m, ih (Or.inl m)]

theorem theorem_275 (n : N) :
    ∃ g, Prefix op f n g ∧ ∀ h, Prefix op f n h → ∀ i, i ≤ n → h i = g i := by
  obtain ⟨g, p⟩ := exists_prefix op f n
  exact ⟨g, p, fun _ q => agree op f q p⟩

noncomputable def partialValue (n : N) : N → Complex N := Classical.choose (theorem_275 op f n)

theorem prefix_spec (n : N) : Prefix op f n (partialValue op f n) :=
  (Classical.choose_spec (theorem_275 op f n)).1

theorem theorem_276 (n : N) :
    partialValue op f (n + 1) (n + 1) = op (partialValue op f n n) (f (n + 1)) := by
  have h := prefix_spec op f (n + 1)
  have k : Prefix op f n (partialValue op f (n + 1)) :=
    ⟨h.1, fun i l => h.2 i (theorem_15 l (theorem_18 n 1))⟩
  rw [h.2 n (theorem_18 n 1), agree op f k (prefix_spec op f n) n (le_refl n)]

/-- Definition 69. -/
noncomputable def fold (n : N) : Complex N := partialValue op f n n

theorem theorem_277 : fold op f 1 = f 1 := (prefix_spec op f 1).1
theorem theorem_278 (n : N) : fold op f (n + 1) = op (fold op f n) (f (n + 1)) :=
  theorem_276 op f n

noncomputable def sum (f : N → Complex N) (n : N) := fold (· + ·) f n
noncomputable def prod (f : N → Complex N) (n : N) := fold (· * ·) f n


def natReal (n : N) := Real.pos (Cut.natural n)
def natComplex (n : N) := ofReal (natReal n)

theorem nat_inj {a b : N} (h : natComplex a = natComplex b) : a = b :=
  (QPos.theorem_111 a b).2.1.mp (Cut.principal_inj (Real.pos.inj (ofReal_inj h)))

theorem ofReal_add (a b : Real N) : ofReal (a + b) = ofReal a + ofReal b := by
  ext <;> simp [ofReal]

theorem nat_add (a b : N) : natComplex (a + b) = natComplex a + natComplex b := by
  unfold natComplex natReal Cut.natural
  rw [← (QPos.theorem_112 a b).1, Cut.principal_add]
  exact ofReal_add (natReal a) (natReal b)

theorem nat_one : natComplex (1 : N) = 1 := rfl

theorem theorem_279 (x : Complex N) (n : N) :
    sum (fun _ => x) n = x * natComplex n := by
  unfold sum
  apply induct (fun m => fold (· + ·) (fun _ => x) m = x * natComplex m)
  · rw [theorem_277, nat_one, theorem_222]
  · intro m ih
    rw [← add_one, theorem_278, ih, nat_add, nat_one, theorem_227, theorem_222]

theorem theorem_280 : fold op f (1 + 1) = op (f 1) (f (1 + 1)) := by
  rw [theorem_278, theorem_277]

theorem theorem_281 [Std.Associative op] [Std.Commutative op] (x y : N) :
    fold op f (x + y) = op (fold op f x) (fold op (fun i => f (x + i)) y) := by
  apply induct (fun t => fold op f (x + t) = op (fold op f x) (fold op (fun i => f (x + i)) t))
  · rw [theorem_278, theorem_277]
  · intro t ih
    rw [← add_one, ← theorem_5, theorem_278, ih, theorem_278, theorem_5 x t 1]
    ac_rfl

theorem theorem_282 [Std.Associative op] [Std.Commutative op] (g : N → Complex N) (n : N) :
    fold op (fun i => op (f i) (g i)) n = op (fold op f n) (fold op g n) := by
  apply induct (fun t => fold op (fun i => op (f i) (g i)) t = op (fold op f t) (fold op g t))
  · rw [theorem_277, theorem_277, theorem_277]
  · intro t ih
    rw [← add_one, theorem_278, theorem_278, theorem_278, ih]
    ac_rfl

theorem fold_congr {f g : N → Complex N} (h : ∀ i, i ≤ n → f i = g i) :
    fold op f n = fold op g n := by
  revert h
  apply induct (fun t => (∀ i, i ≤ t → f i = g i) → fold op f t = fold op g t)
  · intro k
    rw [theorem_277, theorem_277, k 1 (le_refl 1)]
  · intro t ih
    rw [← add_one]
    intro k
    rw [theorem_278, theorem_278, k _ (le_refl _), ih (fun i l => k i (Or.inl (before l)))]

end Gdax.Complex
