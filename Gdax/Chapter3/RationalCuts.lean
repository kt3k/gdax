import Gdax.Chapter3.Multiplication

/-! # Chapter 3, §5. Rational and integral cuts -/

namespace Gdax.Cut
open QPos
open scoped Peano

variable {N : Type} [Peano N] {A B : Cut N} {x y : QPos N}

/-- Definitions 39–41. -/
def Rational (A : Cut N) : Prop := ∃ x, principal x = A
def natural (n : N) : Cut N := principal (embed n)
def Integral (A : Cut N) : Prop := ∃ n : N, natural n = A

theorem principal_lt : principal x < principal y ↔ x < y := by
  constructor
  · rintro ⟨z, h, k⟩
    exact theorem_87 (.inl ⟨QPos.not_lt h, k⟩)
  · exact fun h => ⟨x, QPos.irrefl x, h⟩

theorem principal_inj (e : principal x = principal y) : x = y := by
  rcases (theorem_81 x y).1 with q | g | l
  · exact q
  · exact False.elim ((theorem_123 _ _).2.1 e (principal_lt.mpr g))
  · exact False.elim ((theorem_123 _ _).2.2.1 e (principal_lt.mpr l))

theorem theorem_154 (x y : QPos N) :
    (x > y ↔ principal x > principal y) ∧ (x = y ↔ principal x = principal y) ∧
    (x < y ↔ principal x < principal y) :=
  ⟨principal_lt.symm, ⟨congrArg principal, principal_inj⟩, principal_lt.symm⟩

theorem principal_op (f : Operation N) (x y : QPos N) :
    principal (f.op x y) = f.lift (principal x) (principal y) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, e⟩ := f.split (show z < f.op x y from hz)
    exact ⟨a, b, ha, hb, e⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact f.both ha hb

theorem principal_add (x y : QPos N) : principal (x + y) = principal x + principal y :=
  principal_op sum x y

theorem principal_mul (x y : QPos N) : principal (x * y) = principal x * principal y :=
  principal_op product x y

theorem principal_div (x y : QPos N) : principal (x / y) = principal x / principal y := by
  apply (theorem_146 _ _ (principal y)).2.1
  rw [← principal_mul, div_mul, theorem_142 _ (principal y), mul_div]

theorem theorem_155 (x y : QPos N) :
    principal (x + y) = principal x + principal y ∧
    (∀ h : x > y, principal (QPos.difference h) = difference (principal_lt.mpr h)) ∧
    principal (x * y) = principal x * principal y ∧
    principal (x / y) = principal x / principal y := by
  refine ⟨principal_add x y, ?_, principal_mul x y, principal_div x y⟩
  intro h
  apply (theorem_136 _ _ (principal y)).2.1
  rw [theorem_130 _ (principal y), ← principal_add, QPos.difference_spec,
      theorem_130 _ (principal y), difference_spec]

def integer (n : N) : {A : Cut N // Integral A} := ⟨natural n, n, rfl⟩

theorem theorem_156 :
    ∃ p : Peano {A : Cut N // Integral A},
      p.one = integer (1 : N) ∧ ∀ n : N, p.succ (integer n) = integer (Peano.succ n) := by
  apply peanoImage integer
  · exact fun {x y} e => (theorem_111 x y).2.1.mp (principal_inj (congrArg Subtype.val e))
  · intro a
    obtain ⟨x, hx⟩ := a.property
    exact ⟨x, Subtype.ext hx⟩

theorem theorem_157 (A : Cut N) (x : QPos N) :
    A = principal x ↔ ¬ A.lower x ∧ ∀ y, ¬ A.lower y → x ≤ y := by
  constructor
  · rintro rfl
    exact ⟨QPos.irrefl x, fun _ h => QPos.not_lt h⟩
  · rintro ⟨hx, h⟩
    apply ext
    intro y
    refine ⟨fun hy => separate hy hx, fun l => Classical.byContradiction ?_⟩
    exact fun ny => QPos.irrefl x (theorem_87 (.inl ⟨h y ny, l⟩))

theorem theorem_158 (A : Cut N) (x : QPos N) :
    (A.lower x ↔ principal x < A) ∧ (¬ A.lower x ↔ principal x ≥ A) := by
  have iff : A.lower x ↔ principal x < A := by
    constructor
    · exact fun h => ⟨x, QPos.irrefl x, h⟩
    · rintro ⟨z, nz, hz⟩
      exact down_le hz (QPos.not_lt nz)
  refine ⟨iff, ?_⟩
  rw [iff]
  constructor
  · intro h
    rcases (theorem_123 A (principal x)).1 with e | g | l
    · exact Or.inr e
    · exact False.elim (h g)
    · exact Or.inl l
  · exact fun le l => irrefl A (theorem_127 (.inl ⟨le, l⟩))

theorem theorem_159 (h : A < B) : ∃ z, A < principal z ∧ principal z < B := by
  obtain ⟨x, nx, hx⟩ := h
  obtain ⟨z, hz, l⟩ := B.raise hx
  exact ⟨z, ⟨x, nx, l⟩, (theorem_158 B z).1.mp hz⟩

/-- Choose x in (A, z/B), then put y = z/x. -/
theorem theorem_160 (h : A * B < principal x) :
    ∃ u v, x = u * v ∧ A < principal u ∧ B < principal v := by
  have l : A < principal x / B := by
    apply (theorem_146 _ _ B).2.2
    rw [theorem_142 (principal x / B), mul_div]
    exact h
  obtain ⟨u, hu, k⟩ := theorem_159 l
  refine ⟨u, x / u, (QPos.mul_div x u).symm, hu, ?_⟩
  have p := (theorem_145 _ _ B).2.2 k
  rw [theorem_142 (principal x / B), mul_div] at p
  apply (theorem_146 _ _ (principal u)).2.2
  rw [← principal_mul, div_mul, theorem_142]
  exact p

end Gdax.Cut
