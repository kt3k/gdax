# Gdax

[![Lean](https://github.com/kt3k/gdax/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/kt3k/gdax/actions/workflows/lean.yml)

A Lean 4 formalization of Edmund Landau’s *Foundations of Analysis*, following the [English text](https://github.com/kt3k/gda/tree/main/site/src/pages/en). The numbers below match the book.

## Proof guide

All 301 numbered theorems have Lean proofs. The library covers the five Peano axioms and all 73 definitions. Related definitions sometimes share a declaration, such as the two directions of an order relation.

- [Chapter 1](Gdax/Chapter1) · Definitions 1–6 and Theorems 1–36. [Axioms](Gdax/Chapter1/Axioms.lean), [addition](Gdax/Chapter1/Addition.lean), [order](Gdax/Chapter1/Order.lean), and [multiplication](Gdax/Chapter1/Multiplication.lean).
- [Chapter 2](Gdax/Chapter2) · Definitions 7–27 and Theorems 37–115. [Fractions](Gdax/Chapter2/Equivalence.lean), [order](Gdax/Chapter2/Order.lean), [addition](Gdax/Chapter2/Addition.lean), [multiplication](Gdax/Chapter2/Multiplication.lean), [positive rationals](Gdax/Chapter2/Rationals.lean), and [the natural number embedding](Gdax/Chapter2/Integers.lean).
- [Chapter 3](Gdax/Chapter3) · Definitions 28–42 and Theorems 116–162. [Cuts and order](Gdax/Chapter3/Order.lean), [common construction](Gdax/Chapter3/Operations.lean), [addition](Gdax/Chapter3/Addition.lean), [multiplication](Gdax/Chapter3/Multiplication.lean), [rational cuts](Gdax/Chapter3/RationalCuts.lean), and [square roots and irrationality](Gdax/Chapter3/SquareRoots.lean).
- [Chapter 4](Gdax/Chapter4) · Definitions 43–56 and Theorems 163–205. [Signed reals and order](Gdax/Chapter4/Order.lean), [addition](Gdax/Chapter4/Addition.lean), [multiplication](Gdax/Chapter4/Multiplication.lean), and [Dedekind completeness](Gdax/Chapter4/Completeness.lean).
- [Chapter 5](Gdax/Chapter5) · Definitions 57–73 and Theorems 206–301. [Complex arithmetic](Gdax/Chapter5/Arithmetic.lean), [division and conjugation](Gdax/Chapter5/Division.lean), [absolute values](Gdax/Chapter5/AbsoluteValue.lean), [finite sums and products](Gdax/Chapter5/Finite.lean), [reindexing](Gdax/Chapter5/Reindex.lean), [intervals](Gdax/Chapter5/Intervals.lean), [integer powers](Gdax/Chapter5/Exponents.lean), and [the real embedding and imaginary unit](Gdax/Chapter5/Embedding.lean).

The starting point is an arbitrary type `N` with a `Gdax.Peano N` instance. The first number is one. Theorems 4 and 28 construct addition and multiplication row by row and prove uniqueness. Classical choice selects the operations from these proofs. The library uses Lean core, with no Mathlib dependency.

### Reading the formalization

The declaration names follow the book. For instance, the following Lean file checks the types of the completeness theorem and the final representation theorem, then applies the triangle inequality.

```lean
import Gdax

open Gdax
#check Real.theorem_205
#check Complex.theorem_301

example {N : Type} [Peano N] (x y : Complex N) :
    Complex.abs (x + y) ≤ Complex.abs x + Complex.abs y :=
  Complex.theorem_271 x y
```

The proofs sometimes use a different route from Landau’s. For example, Theorems 274 and 283 use a double fold over a permutation matrix. The intervals in Theorems 284–286 use a starting index and a positive length. In Definition 71 the exponent is a difference of positive integers. The lemma `Complex.Integer.integral_iff` identifies these exponents with the integers of Definition 51. The public `power` operation requires a nonzero base or a positive exponent.

The text of [Theorem 203](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-4.md) contains an interrupted formula. The Lean statement follows the sign cases in its proof. Multiplying a strict inequality by a positive number preserves it, multiplying by zero gives equality, and multiplying by a negative number reverses it.

## Verification

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. Elan selects the version in `lean-toolchain`.

```sh
lake build
lake env lean scripts/Check.lean
```

CI runs both commands on pushes and pull requests. The build treats warnings, including unfinished proofs, as errors. The [audit](scripts/Check.lean) checks that each theorem numbered 1–301 is present and depends only on Lean’s standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). For example, use `#print axioms Gdax.Peano.theorem_27` after `import Gdax` to inspect the well-ordering proof. Matching each Lean statement to the text is a separate review step.

## Key Definitions and Theorems from *Foundations of Analysis*

Edmund Landau’s [*Foundations of Analysis*](https://github.com/kt3k/gda/tree/main/site/src/pages/en) contains 5 axioms, 73 definitions, and 301 theorems across five chapters. This outline keeps the original numbering, uses modern notation, and groups related results.

## [Chapter 1. Natural Numbers](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-1.md)

- **Axioms 1–5 (Peano axioms)**
  1. $1\in\mathbb N$
  2. Every natural number $x$ has a unique successor $x'$.
  3. $x'\ne 1$
  4. $x'=y'\Rightarrow x=y$
  5. Every subset of $\mathbb N$ that contains $1$ and is closed under the successor operation equals $\mathbb N$ (mathematical induction).
- **Definition 1 (Addition)** $x+1=x',\quad x+y'=(x+y)'$
- **Definitions 2–3 (Order)** $x<y\iff\exists z\in\mathbb N,\ x+z=y$
- **Definition 6 (Multiplication)** $x\cdot 1=x,\quad xy'=xy+x$

### Key theorems

- **4, 28** The recursive rules uniquely determine addition and multiplication.
- **5–6, 29–31** Commutative, associative, and distributive laws
- **10, 15** Trichotomy and transitivity of order
- **19–20, 32–33** Adding or multiplying both sides by the same natural number preserves and reflects order.
- **25–26** No natural number lies strictly between a number and its successor.
- **27** Well-ordering principle. Every nonempty subset of the natural numbers has a least element.

## [Chapter 2. Fractions](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-2.md)

- **Definition 7 (Fraction)** Write an ordered pair $(a,b)$ of natural numbers as $\frac ab$.
- **Definition 8 (Equivalence)** $\frac ab\sim\frac cd\iff ad=bc$
- **Definitions 9–10 (Order)** $\frac ab<\frac cd\iff ad<bc$
- **Definition 13 (Addition)** $\frac ab+\frac cd=\frac{ad+bc}{bd}$
- **Definition 15 (Multiplication)** $\frac ab\cdot\frac cd=\frac{ac}{bd}$
- **Definition 16 (Positive rational number)** An equivalence class of fractions
- **Definition 25 (Positive integer)** An equivalence class containing a fraction of the form $\frac n1$

### Key theorems

- **37–39** The relation on fractions is reflexive, symmetric, and transitive.
- **44–47, 56, 68** Order, addition, and multiplication are independent of the choice of representatives.
- **91** Between any two distinct positive rational numbers lies another positive rational number.
- **101** Positive differences exist and are unique.
- **110** Quotients exist and are unique.
- **111–114** The natural numbers embed into the positive rationals.
- **115** Archimedean property ($x,y>0\Rightarrow\exists n\in\mathbb N,\ nx>y$)

## [Chapter 3. Cuts](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-3.md)

- **Definition 28 (Dedekind cut)** A set $A\subseteq\mathbb Q_{>0}$ with three properties
  - It is nonempty and does not contain every positive rational.
  - It is downward closed.
  - It has no greatest element.
- **Definitions 30–31 (Order)** $A<B\iff A\subsetneq B$
- **Definition 34 (Addition)** $A+B=\lbrace a+b\mid a\in A,b\in B\rbrace$
- **Definition 36 (Multiplication)** $AB=\lbrace ab\mid a\in A,b\in B\rbrace$
- **Definitions 37, 39 (Rational cut)** For a positive rational $r$, let $r^*=\lbrace q\in\mathbb Q_{>0}\mid q<r\rbrace$.
- **Definition 42 (Irrational number)** A cut that is not rational

### Key theorems

- **123, 126** Inclusion totally orders the cuts.
- **129, 141** The sum and product of two cuts are themselves cuts.
- **132** Rational numbers approximate any cut from above and below to arbitrary precision.
- **140, 153** Positive differences and quotients exist and are unique.
- **154–156** The embedding of positive rationals into cuts preserves order and all four arithmetic operations wherever defined.
- **157** A cut is rational if and only if its upper class has a least element.
- **159** The positive rationals are dense in the positive reals.
- **161** Every positive real number has a unique positive square root.
- **162** Irrational numbers exist ($\sqrt 2\notin\mathbb Q$).

## [Chapter 4. Real Numbers](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-4.md)

- **Definition 43 (Real numbers)** The positive numbers (cuts), zero, and the negative numbers
- **Definition 44 (Absolute value)** $|x|=\max(x,-x)$
- **Definitions 45–48 (Order)** Negative numbers lie below zero and positive numbers above it. Of two negative numbers, the one with the greater absolute value is smaller.
- **Definitions 49–51** Extend the definitions of rational numbers, irrational numbers, and integers to include nonpositive cases.
- **Definitions 52–56** Extend the four arithmetic operations to real numbers using the rules of signs.

### Key theorems

- **167, 171** The real numbers are totally ordered.
- **179** $x+(-x)=0$
- **184** Every real number is the difference of two positive numbers.
- **187** Differences exist and are unique.
- **192** $xy=0\iff x=0\lor y=0$
- **193** $|xy|=|x||y|$
- **204** Division by a nonzero number yields a unique quotient.
- **205 (Dedekind’s fundamental theorem)** If two nonempty classes partition the real numbers and every member of the first is less than every member of the second, a unique real number separates the two classes (completeness of the real numbers).

## [Chapter 5. Complex Numbers](https://github.com/kt3k/gda/blob/main/site/src/pages/en/chapter-5.md)

- **Definition 57 (Complex number)** An ordered pair $(a,b)$ of real numbers
- **Definitions 58–59** $0=(0,0),\quad 1=(1,0)$
- **Definition 60 (Addition)** $(a,b)+(c,d)=(a+c,b+d)$
- **Definition 63 (Multiplication)** $(a,b)(c,d)=(ac-bd,ad+bc)$
- **Definition 65 (Complex conjugate)** $\overline{(a,b)}=(a,-b)$
- **Definition 68 (Absolute value)** $|(a,b)|=\sqrt{a^2+b^2}$
- **Definitions 69–70** Finite sums and products
- **Definition 71** Integer powers
- **Definition 72** Identify each real number $a$ with $(a,0)$.
- **Definition 73 (Imaginary unit)** $i=(0,1)$

### Key theorems

- **209–229** The complex numbers form a field.
- **257–263** Complex conjugation preserves all four arithmetic operations.
- **267** $z\bar z=|z|^2$
- **268–269** $|zw|=|z||w|,\quad |z/w|=|z|/|w|$ (for the quotient, $w\ne 0$)
- **271** Triangle inequality $|z+w|\leq|z|+|w|$
- **273** Reverse triangle inequality $\big||z|-|w|\big|\leq|z-w|$
- **283, 286** Reordering the terms of a finite sum or the factors of a finite product preserves its value.
- **287** $\left|\sum z_k\right|\leq\sum|z_k|$
- **290–297** Laws of exponents
- **298** The embedding of the real numbers into the complex numbers preserves all four arithmetic operations.
- **300** $i^2=-1$
- **301** Every complex number has a unique representation $a+bi$ with real coefficients $a,b$.

## How the number systems fit together

$$
\mathbb N
\xrightarrow{\text{equivalence classes of fractions}}
\mathbb Q_{>0}
\xrightarrow{\text{cuts}}
\mathbb R_{>0}
\xrightarrow{\text{add zero and negatives}}
\mathbb R
\xrightarrow{\text{ordered pairs}}
\mathbb C
$$

Starting from five axioms, Landau constructs each number system in turn and derives the basic laws of complex arithmetic.
