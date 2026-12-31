import Mathlib

open Set MvPolynomial

theorem putnam_1971_b1 (S : Type*) [Mul S]
(hself : ∀ x : S, x * x = x)
(h2 : ∀ x y z : S, (x * y) * z = (y * z) * x)
: (∀ x y z : S, (x * y) * z = x * (y * z)) ∧ (∀ x y : S, x * y = y * x) := by
  have hA : ∀ a b : S, (a * b) * b = b * a := fun a b => by
    rw [h2 a b b, hself b]
  have hB : ∀ a b : S, (a * b) * a = a * b := fun a b => by
    rw [h2 a b a, hA b a]
  have hcomm : ∀ a b : S, a * b = b * a := fun a b => by
    calc
      a * b = (a * b) * (a * b) := (hself (a * b)).symm
      _ = ((a * b) * a) * b := (h2 (a * b) a b).symm
      _ = (a * b) * b := by rw [hB a b]
      _ = b * a := hA a b
  refine ⟨fun x y z => ?_, hcomm⟩
  calc
    (x * y) * z = (y * z) * x := h2 x y z
    _ = x * (y * z) := hcomm (y * z) x
