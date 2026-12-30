/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open C19Bogoliubov C19Jeans LeanDirac Filter Set
open scoped Topology

/-- Both coefficients of the resolved density-wave law are positive. -/
public theorem problem_bogoliubov_coefficients_positive :
    0 < soundSpeedSq ∧ 0 < dispersionCoefficient :=
  C19Bogoliubov.bogoliubov_coefficients_positive

/-- The exact live mode converges at each positive resolved wave number on the
near-critical occupied family. This is not a fixed-background limit. -/
public theorem problem_bogoliubov_live_limit :
    ∀ ξ : ℝ, 0 < ξ →
      (∀ n, pitch n = ξ * Real.sqrt (resolution ξ n)) ∧
      (∀ᶠ n in atTop, ∃ u,
        LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u) ∧
      (∀ᶠ n in atTop,
        Real.cos (timeStep * (resolution ξ n * slowFrequency ξ n)) =
          (tone (periodicSymbol n) (waveSlope ξ n)).re ∧
        timeStep * (resolution ξ n * slowFrequency ξ n) ∈ Ioo 0 Real.pi) ∧
      Tendsto (fun n => (slowFrequency ξ n) ^ 2) atTop
        (𝓝 (bogoliubovFrequencySq ξ)) :=
  C19Bogoliubov.bogoliubov_live_limit
