import PseudoRiemannian.Matter.EnergyConditions.PenroseFermi

/-!
# The quadratic boundary term for a surface parametrization

Restrict a surface parametrization to a line with arbitrary velocity.
Its second derivative is the Hessian evaluated twice on that velocity.
In a chart with vanishing Christoffels the negative normal pairing of
this Hessian gives the full null second fundamental form.
-/

namespace PseudoRiemannian.Penrose

open Filter
open scoped Topology Matrix ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {H : B → V} {z : B} {p : ℝ → V}

private theorem line_derivative (z y : B) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • y) y t := by
  have hd := ((hasDerivAt_id' t).smul_const y).const_add z
  rw [one_smul] at hd
  exact hd

/-- First and second derivatives of any extension of a straight parameter line. -/
theorem surface_line_jet (hH : ContDiffAt ℝ 3 H z) (y : B)
    (he : p =ᶠ[𝓝 0] fun t => H (z + t • y)) :
    HasDerivAt p (fderiv ℝ H z y) 0 ∧
      deriv (deriv p) 0 = fderiv ℝ (fderiv ℝ H) z y y := by
  let l : ℝ → B := fun t => z + t • y
  have h0 : l 0 = z := by simp [l]
  have hL : HasDerivAt l y 0 := line_derivative z y 0
  have hdiff : ContDiffAt ℝ 3 H (l 0) := by rwa [h0]
  have h1 := (hdiff.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hL
  have hv : deriv p =ᶠ[𝓝 0] fun t => fderiv ℝ H (l t) y := by
    filter_upwards [hL.continuousAt (hdiff.eventually (by simp)),
      eventually_eventually_nhds.mpr he] with t ht het
    change ContDiffAt ℝ 3 H (l t) at ht
    have hd := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (line_derivative z y t)
    exact (hd.congr_of_eventuallyEq het).deriv
  have hf : DifferentiableAt ℝ (fderiv ℝ H) (l 0) :=
    (hdiff.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt one_ne_zero
  have h2 := (ContinuousLinearMap.apply ℝ V y).hasFDerivAt.comp_hasDerivAt 0
    (hf.hasFDerivAt.comp_hasDerivAt 0 hL)
  rw [h0] at h1 h2
  exact ⟨h1.congr_of_eventuallyEq he, (h2.congr_of_eventuallyEq hv).deriv⟩

private theorem decompose_pair (y : B) :
    y = ∑ j, y j • Pi.single (M := fun _ : Fin 2 => ℝ) j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem surface_line_velocity (d : B →L[ℝ] V) (E : Fin 2 → V)
    (he : ∀ j, d (Pi.single j 1) = E j) (y : B) :
    d y = ∑ j, y j • E j := by
  conv_lhs => rw [decompose_pair y, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, he]

private theorem inner_sum (g : MetricField 4) (x k : V) (u : Fin 2 → V) :
    g.inner x (∑ i, u i) k = ∑ i, g.inner x (u i) k := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  exact g.inner_add_left x (u 0) (u 1) k

/-- Negative pairing of the second derivative with the chosen null normal. -/
noncomputable def surfaceShape (g : MetricField 4) (x k : V) (H : B → V) (z : B) : M₂ :=
  Matrix.of fun i j => -g.inner x
    (fderiv ℝ (fderiv ℝ H) z (Pi.single i 1) (Pi.single j 1)) k

theorem surfaceShape_symmetric (g : MetricField 4) (x k : V) (hH : ContDiffAt ℝ 3 H z) :
    (surfaceShape g x k H z)ᵀ = surfaceShape g x k H z := by
  have hs := hH.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 3)
  ext i j
  simp only [surfaceShape, Matrix.transpose_apply, Matrix.of_apply]
  rw [hs.eq (Pi.single j 1) (Pi.single i 1)]

private theorem pair_shape (g : MetricField 4) (x k : V)
    (d : B →L[ℝ] B →L[ℝ] V) (y : B) :
    g.inner x (d y y) k =
      -((Matrix.of (fun i j => -g.inner x (d (Pi.single i 1) (Pi.single j 1)) k) *ᵥ y) ⬝ᵥ y) := by
  conv_lhs => rw [decompose_pair y]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [inner_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs (c : ℝ) (v : V) : g.inner x (c • v) k = c * g.inner x v k :=
    g.inner_smul_left x c v k
  rw [hs, hs]
  ring

/-- The acceleration of each edge realizes the quadratic form of the same
symmetric matrix, including the mixed coefficient for non-axis directions. -/
theorem surfaceShape_acceleration (g : MetricField 4) (x k : V)
    (hH : ContDiffAt ℝ 3 H z) (y : B) (he : p =ᶠ[𝓝 0] fun t => H (z + t • y)) :
    g.inner x (deriv (deriv p) 0) k = -((surfaceShape g x k H z *ᵥ y) ⬝ᵥ y) := by
  rw [(surface_line_jet hH y he).2]
  exact pair_shape g x k _ _

end PseudoRiemannian.Penrose
