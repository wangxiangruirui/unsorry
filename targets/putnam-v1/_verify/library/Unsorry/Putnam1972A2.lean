import Mathlib

open EuclideanGeometry Filter Topology Set

theorem putnam_1972_a2 : (∀ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) → (∀ x y : S, x * y = y * x)) ∧ ∃ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) ∧ ¬(∀ x y z : S, x * (y * z) = (x * y) * z) := by
  constructor
  · intro S _ h x y
    have h1 : (x * (x * y)) * (x * y) = x := (h (x * y) x).2
    rw [(h x y).1] at h1
    have h2 : y * (y * (x * y)) = y * x := congrArg (y * ·) h1
    rwa [(h y (x * y)).1] at h2
  · refine ⟨ULift ℤ, ⟨fun a b => ULift.up (-a.down - b.down)⟩, ?_, ?_⟩
    · intro x y
      constructor
      · apply ULift.ext
        change -x.down - (-x.down - y.down) = y.down
        ring
      · apply ULift.ext
        change -(-y.down - x.down) - x.down = y.down
        ring
    · intro hassoc
      have h0 := hassoc (ULift.up 1) (ULift.up 0) (ULift.up 0)
      have hdown : -(1 : ℤ) - (-(0 : ℤ) - 0) = -(-(1 : ℤ) - 0) - 0 := congrArg ULift.down h0
      omega
