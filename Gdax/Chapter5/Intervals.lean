import Gdax.Chapter5.Reindex

/-! # Chapter 5, §8. Intervals and absolute values

Write [a,x] using its first index a and positive length n. The endpoint
is index a n = a + n - 1. Every nonempty interval has this form. -/

namespace Gdax.Complex
open Peano

variable {N : Type} [Peano N] {i j n : N}

private theorem index_exists (a i : N) : ∃ u, u + 1 = a + i := by
  have h : a + i ≠ 1 := fun e => lt_irrefl a
    (theorem_16 (.inr ⟨theorem_18 a i, e.symm ▸ theorem_24 a⟩))
  obtain ⟨u, hu, _⟩ := theorem_3 _ h
  exact ⟨u, (add_one u).trans hu.symm⟩

noncomputable def index (a i : N) := Classical.choose (index_exists a i)

theorem index_spec (a i : N) : index a i + 1 = a + i := Classical.choose_spec (index_exists a i)

theorem index_one (a : N) : index a 1 = a :=
  (theorem_20 _ _ 1).2.1 (index_spec a 1)

theorem index_add (a i j : N) : index a (i + j) = index a i + j := by
  apply (theorem_20 _ _ 1).2.1
  rw [index_spec, show index a i + j + 1 = index a i + 1 + j by ac_rfl,
      index_spec, theorem_5]

theorem index_shift (a i j : N) : index (a + i) j = index a (i + j) := by
  apply (theorem_20 _ _ 1).2.1
  rw [index_spec, index_spec, theorem_5]

theorem index_inj (a : N) (h : index a i = index a j) : i = j := by
  apply add_cancel (x := a)
  rw [← index_spec, ← index_spec a j, h]

theorem index_le (a : N) : index a i ≤ index a j ↔ i ≤ j := by
  constructor
  · intro h
    have k := next_le h
    rw [index_spec, index_spec, theorem_6 a i, theorem_6 a j] at k
    exact Or.imp (theorem_20 _ _ _).2.2 (theorem_20 _ _ _).2.1 k
  · intro h
    have k := theorem_23 (le_refl a) h
    change a + i ≤ a + j at k
    rw [← index_spec, ← index_spec a j] at k
    exact Or.imp (theorem_20 _ _ _).2.2 (theorem_20 _ _ _).2.1 k

theorem length_exists {a x : N} (h : a ≤ x) : ∃ i, index a i = x := by
  rcases h with ⟨u, rfl⟩ | rfl
  · exact ⟨1 + u, by rw [index_add, index_one]⟩
  · exact ⟨1, index_one _⟩

/-- Definition 70. -/
noncomputable def interval (op : Complex N → Complex N → Complex N)
    (f : N → Complex N) (a n : N) := fold op (fun i => f (index a i)) n

variable (op : Complex N → Complex N → Complex N) (f : N → Complex N)

theorem theorem_284 [Std.Associative op] [Std.Commutative op] (a n m : N) :
    interval op f a (n + m) = op (interval op f a n) (interval op f (index a n + 1) m) := by
  unfold interval
  rw [theorem_281, index_spec]
  simp only [index_shift]

private theorem inside (a : N) (i : N) (l : i ≤ n) :
    a ≤ index a i ∧ index a i ≤ index a n := by
  have k := (index_le a).mpr (theorem_24 i)
  rw [index_one] at k
  exact ⟨k, (index_le a).mpr l⟩

/-- g is f shifted by v, that is, g(i+v) = f(i). -/
theorem theorem_285 (a n v : N) (g : N → Complex N)
    (h : ∀ i, a ≤ i ∧ i ≤ index a n → g (i + v) = f i) :
    interval op f a n = interval op g (a + v) n := by
  apply fold_congr
  intro i hi
  rw [index_shift, theorem_6 v i, index_add, h _ (inside a i hi)]

theorem theorem_286 [Std.Associative op] [Std.Commutative op]
    (e : Complex N) (unit : ∀ x, op x e = x) (a n : N) (s : N → N)
    (h : Corresponds (fun x => a ≤ x ∧ x ≤ index a n) (fun x => a ≤ x ∧ x ≤ index a n) s) :
    interval op (fun x => f (s x)) a n = interval op f a n := by
  classical
  have exists_t (i : N) : ∃ j, i ≤ n → index a j = s (index a i) := by
    by_cases p : i ≤ n
    · obtain ⟨j, hj⟩ := length_exists (h.maps _ (inside a i p)).1
      exact ⟨j, fun _ => hj⟩
    · exact ⟨1, fun l => False.elim (p l)⟩
  let t := fun i => Classical.choose (exists_t i)
  have ht (i) (l : i ≤ n) : index a (t i) = s (index a i) :=
    Classical.choose_spec (exists_t i) l
  have perm : Corresponds (· ≤ n) (· ≤ n) t := by
    constructor
    · intro i l
      apply (index_le a).mp
      rw [ht i l]
      exact (h.maps _ (inside a i l)).2
    · intro i j l r k
      apply index_inj a
      apply h.inj _ _ (inside a i l) (inside a j r)
      rw [← ht i l, ← ht j r, k]
    · intro j hj
      obtain ⟨x, hx, k⟩ := h.onto _ (inside a j hj)
      obtain ⟨i, rfl⟩ := length_exists hx.1
      have l := (index_le a).mp hx.2
      exact ⟨i, l, index_inj a ((ht i l).trans k)⟩
  unfold interval
  refine Eq.trans ?_ (theorem_283 op e unit (fun i => f (index a i)) t perm)
  exact fold_congr op (fun i l => congrArg f (ht i l).symm)

theorem theorem_287 (n : N) : ∃ a : Real N, abs (sum f n) ≤ a ∧
    sum (fun i => ofReal (abs (f i))) n = ofReal a := by
  unfold sum
  apply induct (fun t => ∃ a : Real N, abs (fold (· + ·) f t) ≤ a ∧
    fold (· + ·) (fun i => ofReal (abs (f i))) t = ofReal a)
  · rw [theorem_277, theorem_277]
    exact ⟨_, Or.inr rfl, rfl⟩
  · intro t ih
    obtain ⟨a, ha, k⟩ := ih
    rw [← add_one, theorem_278, theorem_278, k, ← ofReal_add]
    exact ⟨_, Real.theorem_173 (theorem_271 _ _) (Real.theorem_191 ha (Or.inr rfl)), rfl⟩

theorem theorem_288 (n : N) : ofReal (abs (prod f n)) = prod (fun i => ofReal (abs (f i))) n := by
  unfold prod
  apply induct (fun t => ofReal (abs (fold (· * ·) f t)) =
    fold (· * ·) (fun i => ofReal (abs (f i))) t)
  · rw [theorem_277, theorem_277]
  · intro t ih
    rw [← add_one, theorem_278, theorem_278, theorem_268, ofReal_mul, ih]

theorem theorem_289 (n : N) : prod f n = 0 ↔ ∃ i, i ≤ n ∧ f i = 0 := by
  unfold prod
  apply induct (fun t => fold (· * ·) f t = 0 ↔ ∃ i, i ≤ t ∧ f i = 0)
  · rw [theorem_277]
    constructor
    · exact fun h => ⟨1, le_refl 1, h⟩
    · rintro ⟨i, hi, p⟩
      rw [le_antisymm hi (theorem_24 i)] at p
      exact p
  · intro t ih
    rw [← add_one, theorem_278, theorem_221, ih]
    constructor
    · rintro (⟨i, hi, p⟩ | h)
      · exact ⟨i, Or.inl (before hi), p⟩
      · exact ⟨_, le_refl _, h⟩
    · rintro ⟨i, hi, p⟩
      rcases le_step hi with l | rfl
      · exact Or.inl ⟨i, l, p⟩
      · exact Or.inr p

end Gdax.Complex
