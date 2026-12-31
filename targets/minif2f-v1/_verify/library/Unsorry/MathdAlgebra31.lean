import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_31 (x : NNReal) (u : ℕ → NNReal) (h₀ : ∀ n, u (n + 1) = NNReal.sqrt (x + u n))
  (h₁ : Filter.Tendsto u Filter.atTop (𝓝 9)) : 9 = NNReal.sqrt (x + 9) := by
  have h2 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 9) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr h₁
  have h3 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 (NNReal.sqrt (x + 9))) := by
    have hfun : (fun n => u (n + 1)) = (fun n => NNReal.sqrt (x + u n)) := funext h₀
    rw [hfun]
    exact (NNReal.continuous_sqrt.tendsto (x + 9)).comp (h₁.const_add x)
  exact tendsto_nhds_unique h2 h3
