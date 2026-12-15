import Gdax.Chapter1.Addition

/-! # Chapter 1, §3. Order -/

namespace Gdax.Peano

variable {N : Type} [Peano N]

/-- Definitions 2–3. Lean reads x > y as y < x. -/
scoped instance : LT N := ⟨fun x y => ∃ v, y = x + v⟩

theorem theorem_10 (x y : N) : ExactlyOneOf (x = y) (x > y) (x < y) :=
  theorem_9 x y

theorem theorem_11 {x y : N} (h : x > y) : y < x := h
theorem theorem_12 {x y : N} (h : x < y) : y > x := h

/-- Definitions 4–5. Lean reads x ≥ y as y ≤ x. -/
scoped instance : LE N := ⟨fun x y => x < y ∨ x = y⟩

theorem theorem_13 {x y : N} (h : x ≥ y) : y ≤ x := h
theorem theorem_14 {x y : N} (h : x ≤ y) : y ≥ x := h

theorem lt_irrefl (x : N) : ¬ x < x := no_increment x

theorem theorem_15 {x y z : N} (h : x < y) (k : y < z) : x < z := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  exact ⟨u + v, by rw [hv, hu, theorem_5]⟩

theorem theorem_16 {x y z : N} (h : (x ≤ y ∧ y < z) ∨ (x < y ∧ y ≤ z)) : x < z := by
  rcases h with ⟨h | rfl, k⟩ | ⟨h, k | rfl⟩
  · exact theorem_15 h k
  · exact k
  · exact theorem_15 h k
  · exact h

theorem theorem_17 {x y z : N} (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  rcases k with k | rfl
  · exact Or.inl (theorem_16 (.inl ⟨h, k⟩))
  · exact h

theorem theorem_18 (x y : N) : x + y > x := ⟨y, rfl⟩

/-- The three simultaneous implications in Landau's comparison theorems. -/
def Compare (x y a b : N) : Prop :=
  (x > y → a > b) ∧ (x = y → a = b) ∧ (x < y → a < b)

theorem reflect {x y a b : N} (h : Compare x y a b) : Compare a b x y := by
  have aux {s t : N} (p : Compare x y s t) (k : s < t) : x < y := by
    rcases (theorem_10 x y).1 with e | g | l
    · exact False.elim ((theorem_10 s t).2.2.1 (p.2.1 e) k)
    · exact False.elim ((theorem_10 s t).2.2.2 (p.1 g) k)
    · exact l
  refine ⟨?_, ?_, aux h⟩
  · intro k
    rcases (theorem_10 x y).1 with e | g | l
    · exact False.elim ((theorem_10 a b).2.1 (h.2.1 e) k)
    · exact g
    · exact False.elim ((theorem_10 a b).2.2.2 k (h.2.2 l))
  · intro e
    rcases (theorem_10 x y).1 with q | g | l
    · exact q
    · exact False.elim ((theorem_10 a b).2.1 e (h.1 g))
    · exact False.elim ((theorem_10 a b).2.2.1 e (h.2.2 l))

theorem add_lt {x y : N} (h : x < y) (z : N) : x + z < y + z := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by rw [hv, theorem_5, theorem_6 v z, theorem_5]⟩

theorem theorem_19 (x y z : N) : Compare x y (x + z) (y + z) :=
  ⟨fun h => add_lt h z, fun h => congrArg (· + z) h, fun h => add_lt h z⟩

theorem theorem_20 (x y z : N) : Compare (x + z) (y + z) x y :=
  reflect (theorem_19 x y z)

theorem theorem_21 {x y z u : N} (h : x > y) (k : z > u) : x + z > y + u := by
  apply theorem_15 (add_lt h u)
  rw [theorem_6 x u, theorem_6 x z]
  exact add_lt k x

theorem theorem_22 {x y z u : N} (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) :
    x + z > y + u := by
  rcases h with ⟨h | rfl, k⟩ | ⟨h, k | rfl⟩
  · exact theorem_21 h k
  · rw [theorem_6 _ z, theorem_6 _ u]
    exact add_lt k _
  · exact theorem_21 h k
  · exact add_lt h _

theorem theorem_23 {x y z u : N} (h : x ≥ y) (k : z ≥ u) : x + z ≥ y + u := by
  rcases h with h | rfl
  · exact Or.inl (theorem_22 (.inr ⟨h, k⟩))
  rcases k with k | rfl
  · exact Or.inl (theorem_22 (.inl ⟨Or.inr rfl, k⟩))
  · exact Or.inr rfl

theorem theorem_24 (x : N) : x ≥ 1 := by
  by_cases e : x = 1
  · exact Or.inr e.symm
  obtain ⟨u, hu, _⟩ := theorem_3 x e
  exact Or.inl ⟨u, hu.trans (one_add u).symm⟩

theorem theorem_25 {x y : N} (h : y > x) : y ≥ x + 1 := by
  obtain ⟨u, rfl⟩ := h
  exact theorem_23 (Or.inr rfl) (theorem_24 u)

theorem theorem_26 {x y : N} (h : y < x + 1) : y ≤ x := by
  rcases (theorem_10 x y).1 with e | g | l
  · exact Or.inr e.symm
  · exact Or.inl g
  · exact False.elim (lt_irrefl y (theorem_16 (.inr ⟨h, theorem_25 l⟩)))

/-- Well-ordering. If no lower bound belongs to S, its successor is
also a lower bound. Induction then contradicts the nonemptiness of S. -/
theorem theorem_27 (S : N → Prop) (hne : ∃ y, S y) :
    ∃ m, S m ∧ ∀ n, S n → m ≤ n := by
  apply Classical.byContradiction
  intro none
  have all : ∀ m : N, ∀ n, S n → m ≤ n := by
    apply induct
    · exact fun n _ => theorem_24 n
    · intro m ih n hn
      rcases ih n hn with lt | eq
      · rw [← add_one]
        exact theorem_25 lt
      · exact False.elim (none ⟨m, eq.symm ▸ hn, ih⟩)
  obtain ⟨y, hy⟩ := hne
  exact lt_irrefl y (theorem_16 (.inr ⟨theorem_18 y 1, all (y + 1) y hy⟩))

end Gdax.Peano
