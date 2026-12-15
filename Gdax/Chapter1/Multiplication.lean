import Gdax.Chapter1.Order

/-! # Chapter 1, §4. Multiplication -/

namespace Gdax.Peano

variable {N : Type} [Peano N]

private theorem row_step (a x y : N) :
    a + x + succ y = a + y + succ x := by
  rw [theorem_5, add_succ, theorem_6 x y, ← add_succ, ← theorem_5]

/-- Theorem 28 and Definition 6. The row for x' sends y to xy + y. -/
theorem theorem_28 : UniqueSolution (Recurs (id : N → N) (fun x a => a + x)) := by
  apply fromRows
  apply induct
  · exact ⟨id, rfl, fun y => (add_one y).symm⟩
  · intro x ih
    obtain ⟨f, h, step⟩ := ih
    refine ⟨fun y => f y + y, ?_, ?_⟩
    · change f 1 + 1 = succ x
      rw [h, add_one]
      rfl
    · intro y
      change f (succ y) + succ y = f y + y + succ x
      rw [step, row_step]

noncomputable scoped instance : Mul N := ⟨Classical.choose theorem_28⟩

theorem mul_one (x : N) : x * 1 = x :=
  (Classical.choose_spec theorem_28).1.1 x

theorem mul_succ (x y : N) : x * succ y = x * y + x :=
  (Classical.choose_spec theorem_28).1.2 x y

theorem one_mul (x : N) : 1 * x = x := by
  apply induct (fun u => 1 * u = u)
  · exact mul_one _
  · intro u ih
    rw [mul_succ, ih, add_one]

theorem succ_mul (x y : N) : succ x * y = x * y + y := by
  apply induct (fun u => succ x * u = x * u + u)
  · rw [mul_one, mul_one, add_one]
  · intro u ih
    rw [mul_succ, ih, mul_succ, row_step (x * u) x u]

theorem theorem_29 (x y : N) : x * y = y * x := by
  apply induct (fun u => u * y = y * u)
  · rw [one_mul, mul_one]
  · intro u ih
    rw [succ_mul, ih, mul_succ]

theorem theorem_30 (x y z : N) : x * (y + z) = x * y + x * z := by
  apply induct (fun u => x * (y + u) = x * y + x * u)
  · rw [add_one, mul_succ, mul_one]
  · intro u ih
    rw [add_succ, mul_succ, ih, mul_succ, theorem_5]

theorem add_mul (x y z : N) : (x + y) * z = x * z + y * z := by
  rw [theorem_29, theorem_30, theorem_29 z x, theorem_29 z y]

theorem theorem_31 (x y z : N) : x * y * z = x * (y * z) := by
  apply induct (fun u => x * y * u = x * (y * u))
  · rw [mul_one, mul_one]
  · intro u ih
    rw [mul_succ, ih, mul_succ, theorem_30]

theorem mul_lt {x y : N} (h : x < y) (z : N) : x * z < y * z := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨v * z, add_mul x v z⟩

theorem theorem_32 (x y z : N) : Compare x y (x * z) (y * z) :=
  ⟨fun h => mul_lt h z, fun h => congrArg (· * z) h, fun h => mul_lt h z⟩

theorem theorem_33 (x y z : N) : Compare (x * z) (y * z) x y :=
  reflect (theorem_32 x y z)

theorem theorem_34 {x y z u : N} (h : x > y) (k : z > u) : x * z > y * u := by
  apply theorem_15 (mul_lt h u)
  rw [theorem_29 x u, theorem_29 x z]
  exact mul_lt k x

theorem theorem_35 {x y z u : N} (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) :
    x * z > y * u := by
  rcases h with ⟨h | rfl, k⟩ | ⟨h, k | rfl⟩
  · exact theorem_34 h k
  · rw [theorem_29 _ z, theorem_29 _ u]
    exact mul_lt k _
  · exact theorem_34 h k
  · exact mul_lt h _

theorem theorem_36 {x y z u : N} (h : x ≥ y) (k : z ≥ u) : x * z ≥ y * u := by
  rcases h with h | rfl
  · exact Or.inl (theorem_35 (.inr ⟨h, k⟩))
  rcases k with k | rfl
  · exact Or.inl (theorem_35 (.inl ⟨Or.inr rfl, k⟩))
  · exact Or.inr rfl

end Gdax.Peano
