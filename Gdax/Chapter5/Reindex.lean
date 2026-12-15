import Gdax.Chapter5.Finite

/-! A permutation matrix has one entry per row and column. Folding twice
in either order proves invariance and, with constant ones, Theorem 274. -/

namespace Gdax.Complex
open Peano

variable {N : Type} [Peano N] {m n : N}
variable (op : Complex N → Complex N → Complex N) (e : Complex N)
  (unit : ∀ a, op a e = a)

include unit in
theorem fold_unit (n : N) : fold op (fun _ => e) n = e := by
  apply induct (fun t => fold op (fun _ => e) t = e)
  · exact theorem_277 _ _
  · intro i ih
    rw [← add_one, theorem_278, unit, ih]

include unit in
theorem fold_single [Std.Commutative op] (f : N → Complex N) {i : N}
    (hi : i ≤ n) (rest : ∀ j, j ≤ n → j ≠ i → f j = e) :
    fold op f n = f i := by
  revert hi rest
  apply induct (fun t => i ≤ t → (∀ j, j ≤ t → j ≠ i → f j = e) → fold op f t = f i)
  · intro h _
    rw [theorem_277, le_antisymm h (theorem_24 i)]
  · intro t ih
    rw [← add_one]
    intro h k
    rw [theorem_278]
    rcases le_step h with l | rfl
    · rw [ih l (fun j p => k j (Or.inl (before p))),
          k _ (le_refl _) (Ne.symm (not_last l)), unit]
    · have a : fold op f t = fold op (fun _ => e) t :=
        fold_congr op (fun j p => k j (Or.inl (before p)) (not_last p))
      have swap (x y : Complex N) : op x y = op y x := (inferInstance : Std.Commutative op).comm x y
      rw [a, fold_unit op e unit, swap, unit]

theorem exchange [Std.Associative op] [Std.Commutative op] (g : N → N → Complex N)
    (m n : N) : fold op (fun i => fold op (g i) n) m =
      fold op (fun j => fold op (fun i => g i j) m) n := by
  apply induct (fun t => fold op (fun i => fold op (g i) n) t =
      fold op (fun j => fold op (fun i => g i j) t) n)
  · simp only [theorem_277]
  · intro t ih
    rw [← add_one, theorem_278, ih]
    simp only [theorem_278]
    exact (theorem_282 op (fun j => fold op (fun i => g i j) t) (g (t + 1)) n).symm

/-- A bijection between the two bounded sets of indices. -/
structure Corresponds (P Q : N → Prop) (s : N → N) : Prop where
  maps : ∀ i, P i → Q (s i)
  inj : ∀ i j, P i → P j → s i = s j → i = j
  onto : ∀ j, Q j → ∃ i, P i ∧ s i = j

include unit in
theorem reindex [Std.Associative op] [Std.Commutative op]
    (f : N → Complex N) (s : N → N)
    (h : Corresponds (· ≤ m) (· ≤ n) s) :
    fold op (fun i => f (s i)) m = fold op f n := by
  classical
  let g := fun i j => if s i = j then f j else e
  have row (i) (hi : i ≤ m) : fold op (g i) n = f (s i) := by
    rw [fold_single op e unit (g i) (h.maps i hi)]
    · simp [g]
    · intro j _ k
      exact if_neg (Ne.symm k)
  have col (j) (hj : j ≤ n) : fold op (fun i => g i j) m = f j := by
    obtain ⟨i, hi, eq⟩ := h.onto j hj
    rw [fold_single op e unit (fun i => g i j) hi]
    · exact if_pos eq
    · intro u hu k
      exact if_neg (fun e' => k (h.inj u i hu hi (e'.trans eq.symm)))
  exact (fold_congr op row).symm.trans ((exchange op g m n).trans (fold_congr op col))

theorem theorem_274 (l : m < n) (s : N → N) : ¬ Corresponds (· ≤ m) (· ≤ n) s := by
  intro h
  have eq : sum (fun _ => (1 : Complex N)) m = sum (fun _ => 1) n :=
    reindex (· + ·) 0 theorem_210 (fun _ => 1) s h
  rw [theorem_279, theorem_279, one_mul, one_mul] at eq
  exact (theorem_10 _ _).2.2.1 (nat_inj eq) l

include unit in
theorem theorem_283 [Std.Associative op] [Std.Commutative op]
    (f : N → Complex N) (s : N → N) (h : Corresponds (· ≤ n) (· ≤ n) s) :
    fold op (fun i => f (s i)) n = fold op f n :=
  reindex op e unit f s h

end Gdax.Complex
