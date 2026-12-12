import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobiIndex

/-!
# From a nonfocal screen Jacobi matrix to focusing and comparison

Use a transverse Jacobi system on a two-dimensional Euclidean screen.
The Wronskian vanishes by the symmetric initial shape and tidal matrix.
The logarithmic determinant derivative then satisfies the traced Riccati
inequality. All differentiations and divisions are on strict prefixes.
In particular, a singular Jacobi matrix at the endpoint is permitted.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- A normalized two-column Jacobi system up to the first possible focal
point. In an application the tidal matrix is written in a parallel screen
basis, and its trace R is the null Ricci contraction. The shape and tidal
symmetries are stated using their single off-diagonal entry. -/
structure ScreenJacobi (R : ℝ → ℝ) (T θ₀ : ℝ) where
  J : ℝ → M₂
  V : ℝ → M₂
  tidal : ℝ → M₂
  initial : J 0 = 1
  shape : V 0 0 1 = V 0 1 0
  trace_shape : V 0 0 0 + V 0 1 1 = θ₀
  symmetric : ∀ t ∈ Ico 0 T, tidal t 0 1 = tidal t 1 0
  trace_tidal : ∀ t ∈ Ico 0 T, tidal t 0 0 + tidal t 1 1 = R t
  velocity : ∀ t ∈ Ico 0 T, ∀ i j, HasDerivAt (fun s => J s i j) (V t i j) t
  jacobi : ∀ t ∈ Ico 0 T, ∀ i j,
    HasDerivAt (fun s => V s i j) (-((tidal t * J t) i j)) t
  nonfocal : ∀ t ∈ Ico 0 T, (J t).det ≠ 0

namespace ScreenJacobi

variable {R : ℝ → ℝ} {T θ₀ t : ℝ} (D : ScreenJacobi R T θ₀)

/-- The off-diagonal entry of JᵀV − VᵀJ. -/
noncomputable def wronskian (t : ℝ) : ℝ :=
  (D.J t 0 0 * D.V t 0 1 + D.J t 1 0 * D.V t 1 1) -
    (D.V t 0 0 * D.J t 0 1 + D.V t 1 0 * D.J t 1 1)

private theorem wronskian_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt D.wronskian 0 t := by
  have v := D.velocity t ht
  have a := D.jacobi t ht
  have h := (((v 0 0).mul (a 0 1)).add ((v 1 0).mul (a 1 1))).sub
    (((a 0 0).mul (v 0 1)).add ((a 1 0).mul (v 1 1)))
  convert h using 1 <;> try rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, D.symmetric t ht]
  ring

/-- Wronskian conservation gives symmetry of the optical map without a
postulated twist-free congruence on a neighborhood of the ray. -/
theorem wronskian_zero (ht : t ∈ Ico 0 T) : D.wronskian t = 0 := by
  have hz : D.wronskian 0 = 0 := by
    simp [wronskian, D.initial, D.shape]
  rcases ht.1.eq_or_lt with he | h
  · exact he ▸ hz
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope D.wronskian (fun _ => 0) h
    (fun _ hx => (D.wronskian_deriv (hsub hx)).continuousAt.continuousWithinAt)
    (fun _ hx => D.wronskian_deriv (hsub (Ioo_subset_Icc_self hx)))
  have h' := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
  simpa [hz] using h'.symm

/-- Cofactor contraction of the velocity matrix. -/
noncomputable def rate (t : ℝ) : ℝ :=
  (D.V t 0 0 * D.J t 1 1 + D.J t 0 0 * D.V t 1 1) -
    (D.V t 0 1 * D.J t 1 0 + D.J t 0 1 * D.V t 1 0)

theorem det_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt (fun s => (D.J s).det) (D.rate t) t := by
  have v := D.velocity t ht
  simp only [Matrix.det_fin_two]
  exact ((v 0 0).mul (v 1 1)).sub ((v 0 1).mul (v 1 0))

theorem rate_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt D.rate (2 * (D.V t).det - R t * (D.J t).det) t := by
  have v := D.velocity t ht
  have a := D.jacobi t ht
  have h := (((a 0 0).mul (v 1 1)).add ((v 0 0).mul (a 1 1))).sub
    (((a 0 1).mul (v 1 0)).add ((v 0 1).mul (a 1 0)))
  convert h using 1 <;> try rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, ← D.trace_tidal t ht]
  ring

/-- Trace of V adj(J) divided by det J. -/
noncomputable def expansion (t : ℝ) : ℝ := D.rate t / (D.J t).det

theorem expansion_zero : D.expansion 0 = θ₀ := by
  simpa [expansion, rate, D.initial, Matrix.one_apply] using D.trace_shape

private theorem shear_identity (J V : M₂) :
    ((V 0 0 * J 1 1 + J 0 0 * V 1 1) - (V 0 1 * J 1 0 + J 0 1 * V 1 0))^2 -
      4 * V.det * J.det +
      ((J 0 0 * V 0 1 + J 1 0 * V 1 1) - (V 0 0 * J 0 1 + V 1 0 * J 1 1))^2 =
    ((V 0 0 * J 1 1 - V 0 1 * J 1 0) - (J 0 0 * V 1 1 - J 0 1 * V 1 0))^2 +
      ((J 0 0 * V 0 1 - J 0 1 * V 0 0) + (J 1 1 * V 1 0 - J 1 0 * V 1 1))^2 := by
  simp only [Matrix.det_fin_two]
  ring

theorem rate_sq_ge (ht : t ∈ Ico 0 T) :
    4 * (D.V t).det * (D.J t).det ≤ D.rate t ^ 2 := by
  have h := shear_identity (D.J t) (D.V t)
  have hh : 0 ≤ D.rate t ^ 2 - 4 * (D.V t).det * (D.J t).det + D.wronskian t ^ 2 :=
    h.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  simpa [D.wronskian_zero ht, sub_nonneg] using hh

private theorem ratio_bound {a b c r : ℝ} (hb : b ≠ 0) (hc : 4 * c * b ≤ a ^ 2) :
    ((2 * c - r * b) * b - a * a) / b ^ 2 ≤ -(a / b) ^ 2 / 2 - r := by
  rw [div_pow]
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Traced Riccati inequality with the actual tidal trace retained. -/
theorem riccati (ht : t ∈ Ico 0 T) :
    DifferentiableAt ℝ D.expansion t ∧
      deriv D.expansion t ≤ -(D.expansion t)^2 / 2 - R t := by
  have h := (D.rate_deriv ht).div (D.det_deriv ht) (D.nonfocal t ht)
  exact ⟨h.differentiableAt, h.deriv ▸ ratio_bound (r := R t) (D.nonfocal t ht) (D.rate_sq_ge ht)⟩

include D in
theorem time_le (hneg : θ₀ < 0) (hn : ∀ t ∈ Ico 0 T, 0 ≤ R t) :
    T ≤ -2 / θ₀ := by
  rw [← D.expansion_zero] at hneg ⊢
  exact terminal_time_le hneg (fun _ ht => (D.riccati ht).1)
    (fun t ht => (D.riccati ht).2.trans (sub_le_self _ (hn t ht)))

include D in
/-- The scalar index sign follows from the Jacobi system and nonfocality.
This holds independently of the null convergence hypothesis. -/
theorem nonneg_index (hT : 0 ≤ T) (hR : ContinuousOn R (Icc 0 T))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (he : f T = 0) :
    0 ≤ tracedIndexForm R T θ₀ f := by
  rw [← D.expansion_zero]
  exact tracedIndexForm_nonneg_of_riccati hT hR (fun _ h => D.riccati h) hf he

end ScreenJacobi
end PseudoRiemannian.Penrose
