import Gdax.Chapter3.RationalCuts

/-! # Chapter 3, §5. Square roots and irrational numbers -/

namespace Gdax.Cut
open QPos
open scoped Peano

variable {N : Type} [Peano N]

private theorem smaller (x y : QPos N) : ∃ t, t < x ∧ t < y := by
  rcases QPos.total x y with k | k
  · obtain ⟨t, h⟩ := theorem_90 x
    exact ⟨t, h, theorem_87 (.inr ⟨h, k⟩)⟩
  · obtain ⟨t, h⟩ := theorem_90 y
    exact ⟨t, theorem_87 (.inr ⟨h, k⟩), h⟩

-- With d < 1, (x+d)² = x² + (x+(x+d))d < x² + (x+(x+1))d.
private theorem raise_square {x y : QPos N} (h : x * x < y) :
    ∃ z, x < z ∧ z * z < y := by
  obtain ⟨v, hv, _⟩ := theorem_101 h
  obtain ⟨d, l, r⟩ := smaller 1 (v / (x + (x + 1)))
  have m := mul_right r (x + (x + 1))
  rw [QPos.mul_div] at m
  have k := (theorem_105 _ _ d).2.2 (add_right (add_right l x) x)
  have p := add_right (theorem_86 k m) (x * x)
  rw [hv, theorem_102 _ d, theorem_104, theorem_104 d x d] at p
  refine ⟨x + d, theorem_94 x d, ?_⟩
  rw [theorem_104, theorem_102 (x + d) x, theorem_104, theorem_93, theorem_102 x d,
      theorem_102 (x + d) d, theorem_104 d x d]
  exact p

def root (A : Cut N) : Cut N where
  lower := fun x => A.lower (x * x)
  inhabited := by
    obtain ⟨y, hy⟩ := A.inhabited
    obtain ⟨x, l, r⟩ := smaller 1 y
    have h := mul_right l x
    rw [mul_one] at h
    exact ⟨x, A.down hy (theorem_86 h r)⟩
  proper := by
    obtain ⟨y, hy⟩ := A.proper
    let x := y + 1
    have l : y < x := theorem_94 _ _
    have r : 1 < x := by unfold x; rw [theorem_92]; exact theorem_94 _ _
    have h := mul_right r x
    rw [mul_one] at h
    exact ⟨x, theorem_119 hy (theorem_86 l h)⟩
  down := fun a h => A.down a (theorem_107 h h)
  raise := by
    intro x hx
    obtain ⟨y, hy, l⟩ := A.raise hx
    obtain ⟨z, h, k⟩ := raise_square l
    exact ⟨z, A.down hy k, h⟩

private theorem square_bound {A : Cut N} {x y : QPos N} (h : A.lower (x * y)) :
    A.lower (x * x) ∨ A.lower (y * y) := by
  rcases QPos.total x y with l | l
  · exact Or.inl (down_le h (theorem_109 (Or.inr rfl) l))
  · exact Or.inr (down_le h (theorem_109 l (Or.inr rfl)))

theorem root_spec (A : Cut N) : root A * root A = A := by
  rcases (theorem_123 (root A * root A) A).1 with e | g | l
  · exact e
  · obtain ⟨_, na, ⟨x, y, hx, hy, rfl⟩⟩ := g
    rcases QPos.total x y with h | h
    · exact False.elim (na (down_le hy (theorem_109 h (Or.inr rfl))))
    · exact False.elim (na (down_le hx (theorem_109 (Or.inr rfl) h)))
  · obtain ⟨z, p, q⟩ := theorem_159 l
    obtain ⟨x, y, rfl, a, b⟩ := theorem_160 p
    rcases square_bound ((theorem_158 A _).1.mpr q) with hx | hy
    · exact False.elim ((theorem_158 (root A) x).2.mpr (Or.inl a) hx)
    · exact False.elim ((theorem_158 (root A) y).2.mpr (Or.inl b) hy)

theorem theorem_161 (A : Cut N) : Peano.UniqueSolution (fun X => X * X = A) := by
  refine ⟨root A, root_spec A, ?_⟩
  intro X h
  have e := h.trans (root_spec A).symm
  rcases (theorem_123 X (root A)).1 with q | g | l
  · exact q
  · exact False.elim ((theorem_123 _ _).2.1 e (theorem_147 g g))
  · exact False.elim ((theorem_123 _ _).2.2.1 e (theorem_147 l l))

/-- Definition 42. -/
def Irrational (A : Cut N) : Prop := ¬ Rational A

-- If yr = x and r² = 2, then (x-y)r = 2y-x. This contradicts
-- minimality of y, since 1 < r < 2 gives 0 < x-y < y.
theorem no_rational_sqrt_two (r : QPos N) (sq : r * r = 1 + 1) : False := by
  have lower : (1 : QPos N) < r := by
    apply Classical.byContradiction
    intro h
    have k := theorem_109 (QPos.not_lt h) (QPos.not_lt h)
    rw [mul_one, sq] at k
    exact QPos.irrefl 1 (theorem_87 (.inr ⟨theorem_94 1 1, k⟩))
  have upper := mul_right lower r
  rw [mul_one, sq] at upper
  let S := fun y : N => ∃ x : N, embed y * r = embed x
  have ne : ∃ y, S y := by
    obtain ⟨⟨x, y⟩, hr⟩ := rep r
    exact ⟨y, x, by rw [hr]; exact theorem_114 x y⟩
  obtain ⟨y, ⟨x, hr⟩, least⟩ := Peano.theorem_27 S ne
  have l := mul_right lower (embed y)
  have g := mul_right upper (embed y)
  rw [mul_one, hr] at l
  have twice : embed y * (1 + 1) = embed (y + y) := by
    rw [theorem_104, mul_one, ← (theorem_112 y y).1]
  rw [hr, twice] at g
  obtain ⟨u, hu⟩ := (theorem_111 y x).2.2.mp l
  obtain ⟨v, hv⟩ := (theorem_111 x (y + y)).2.2.mp g
  have small : u < y := by
    have k := (theorem_111 x (y + y)).2.2.mp g
    rw [hu, Peano.theorem_6 y u] at k
    exact (Peano.theorem_20 u y y).2.2 k
  have sol : S u := by
    refine ⟨v, ?_⟩
    apply (theorem_97 _ _ (embed x)).2.1
    calc
      _ = embed u * r + embed y * r := by rw [hr]
      _ = r * (embed y + embed u) := by rw [theorem_104]; ac_rfl
      _ = embed x * r := by rw [(theorem_112 y u).1, ← hu, theorem_102]
      _ = embed y * (r * r) := by rw [← theorem_103, hr]
      _ = embed (y + y) := by rw [sq, twice]
      _ = embed v + embed x := by rw [hv, ← (theorem_112 x v).1, theorem_92]
  exact Peano.lt_irrefl y (Peano.theorem_16 (.inl ⟨least u sol, small⟩))

theorem theorem_162 : ∃ A : Cut N, Irrational A := by
  refine ⟨root (principal (1 + 1)), ?_⟩
  rintro ⟨r, e⟩
  apply no_rational_sqrt_two r
  apply principal_inj
  rw [principal_mul, e, root_spec]

end Gdax.Cut
