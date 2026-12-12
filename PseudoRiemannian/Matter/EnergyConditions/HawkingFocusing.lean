import PseudoRiemannian.Matter.EnergyConditions.PenroseScreen
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Timelike focal time in four spacetime dimensions

For a timelike normal geodesic, write the Jacobi equation in a parallel
orthonormal frame of its three-dimensional normal space. Initial data are
the identity and a symmetric shape matrix. Symmetry of the tidal matrix
conserves the Wronskian and gives a symmetric Riccati matrix up to the first
focal point. Its trace satisfies the expansion inequality with coefficient
`1/3`. Nonnegative tidal trace and negative initial expansion force a
singular Jacobi matrix by proper time `-3/θ₀`.

The curvature bridge identifies the tidal trace with the coordinate
Ricci contraction for any orthonormal frame perpendicular to the
unit tangent.
-/

namespace PseudoRiemannian.Hawking

open Set Filter
open scoped Matrix Topology

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The normal Jacobi equation in parallel orthonormal coordinates along
a unit timelike geodesic. The trace of the tidal matrix represents the
timelike Ricci contraction in this convention. -/
structure TimelikeJacobiSystem (R J V : ℝ → M₃) (T : ℝ) : Prop where
  initial : J 0 = 1
  shape : (V 0)ᵀ = V 0
  tidal_symm : ∀ t ∈ Icc 0 T, (R t)ᵀ = R t
  velocity : ∀ t ∈ Icc 0 T, ∀ i j, HasDerivAt (fun s => J s i j) (V t i j) t
  equation : ∀ t ∈ Icc 0 T, ∀ i j,
    HasDerivAt (fun s => V s i j) (-((R t * J t) i j)) t

private theorem mul_deriv {A B : ℝ → M₃} {A' B' : M₃} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t) (i j : Fin 3) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hA i k).fun_mul (hB k j)))

private theorem det_differentiable {A : ℝ → M₃} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) t) :
    DifferentiableAt ℝ (fun s => (A s).det) t := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.mul (differentiableAt_const _) ?_
  exact DifferentiableAt.fun_finsetProd (u := Finset.univ) fun i _ => hA (σ i) i

private theorem inv_differentiable {A : ℝ → M₃} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) t)
    (hdet : (A t).det ≠ 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det_differentiable hA).inv hdet).mul (det_differentiable fun a b => ?_)
  by_cases e : a = j
  · subst a
    simp [Matrix.updateRow_apply]
  · simpa [Matrix.updateRow_apply, e] using hA a b

/-- The trace of the square of a symmetric spatial matrix bounds one third
of the square of its trace. -/
theorem trace_square_ge (A : M₃) (hA : Aᵀ = A) :
    A.trace ^ 2 / 3 ≤ (A * A).trace := by
  have hsym (i j : Fin 3) : A j i = A i j :=
    congrArg (fun M : M₃ => M i j) hA
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 0 - A 2 2),
    sq_nonneg (A 1 1 - A 2 2), sq_nonneg (A 0 1), sq_nonneg (A 0 2),
    sq_nonneg (A 1 2)]

namespace TimelikeJacobiSystem

variable {R J V : ℝ → M₃} {T t : ℝ}

private theorem wronskian_deriv (H : TimelikeJacobiSystem R J V T)
    (ht : t ∈ Icc 0 T) (i j : Fin 3) :
    HasDerivAt (fun s => ((J s)ᵀ * V s - (V s)ᵀ * J s) i j) 0 t := by
  have hJ := H.velocity t ht
  have hV : ∀ a b, HasDerivAt (fun s => V s a b) ((-(R t * J t)) a b) t :=
    H.equation t ht
  refine ((mul_deriv (fun a b => hJ b a) hV i j).sub
    (mul_deriv (fun a b => hV b a) hJ i j)).congr_deriv ?_
  change (((V t)ᵀ * V t + (J t)ᵀ * -(R t * J t) -
    ((-(R t * J t))ᵀ * J t + (V t)ᵀ * V t)) i j) = 0
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, H.tidal_symm t ht, mul_neg,
    neg_mul, mul_assoc]
  rw [add_comm (_ * _) (-( _ * _)), sub_self, Matrix.zero_apply]

/-- The matrix Wronskian vanishes, including at singular Jacobi matrices. -/
theorem wronskian (H : TimelikeJacobiSystem R J V T) (ht : t ∈ Icc 0 T) :
    (J t)ᵀ * V t = (V t)ᵀ * J t := by
  have hzero : (J 0)ᵀ * V 0 = (V 0)ᵀ * J 0 := by simp [H.initial, H.shape]
  rcases ht.1.eq_or_lt with he | hpos
  · rwa [← he]
  ext i j
  let f (s : ℝ) := ((J s)ᵀ * V s - (V s)ᵀ * J s) i j
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hpos
    (fun s hs => (H.wronskian_deriv (hsub hs) i j).continuousAt.continuousWithinAt)
    (fun s hs => H.wronskian_deriv (hsub (Ioo_subset_Icc_self hs)) i j)
  have hval : f t - f 0 = 0 := by
    have hh := (eq_div_iff (sub_ne_zero.mpr hpos.ne')).mp hs
    simpa using hh.symm
  have hf0 : f 0 = 0 := by simp [f, hzero]
  rw [hf0, sub_zero] at hval
  exact sub_eq_zero.mp hval

/-- The normal shape operator where the Jacobi matrix is invertible. -/
noncomputable def shapeAt (J V : ℝ → M₃) (t : ℝ) : M₃ := V t * (J t)⁻¹

/-- Trace of the normal shape operator before a focal point. -/
noncomputable def expansion (J V : ℝ → M₃) (t : ℝ) : ℝ := (shapeAt J V t).trace

theorem expansion_zero (H : TimelikeJacobiSystem R J V T) :
    expansion J V 0 = (V 0).trace := by simp [expansion, shapeAt, H.initial]

theorem shapeAt_symmetric (H : TimelikeJacobiSystem R J V T) (ht : t ∈ Icc 0 T)
    (hdet : (J t).det ≠ 0) : (shapeAt J V t)ᵀ = shapeAt J V t := by
  have hu := isUnit_iff_ne_zero.mpr hdet
  have hleft : ((J t)⁻¹)ᵀ * (J t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
  have hw := congrArg (fun M : M₃ => ((J t)⁻¹)ᵀ * M * (J t)⁻¹) (H.wronskian ht)
  simp only [← mul_assoc, hleft, one_mul] at hw
  rw [mul_assoc (((J t)⁻¹)ᵀ * (V t)ᵀ), Matrix.mul_nonsing_inv _ hu, mul_one] at hw
  simpa only [shapeAt, Matrix.transpose_mul] using hw.symm

/-- The differentiable normal shape operator solves the matrix Riccati equation
at every time when the Jacobi matrix is invertible. -/
theorem shapeAt_deriv (H : TimelikeJacobiSystem R J V T) (ht : t ∈ Icc 0 T)
    (hdet : (J t).det ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun s => shapeAt J V s i j)
      ((-(R t) - shapeAt J V t * shapeAt J V t) i j) t := by
  let B := shapeAt J V
  let B' : M₃ := fun a b => deriv (fun s => B s a b) t
  have hJ := H.velocity t ht
  have hV := H.equation t ht
  have hdJ (a b : Fin 3) : DifferentiableAt ℝ (fun s => J s a b) t :=
    (hJ a b).differentiableAt
  have hdB (a b : Fin 3) : HasDerivAt (fun s => B s a b) (B' a b) t := by
    apply DifferentiableAt.hasDerivAt
    unfold B shapeAt
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ =>
      (hV a k).differentiableAt.mul (inv_differentiable hdJ hdet k b)
  have hBJ {s : ℝ} (hs : (J s).det ≠ 0) : B s * J s = V s :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hs)
  have hnear : ∀ᶠ s in 𝓝 t, (J s).det ≠ 0 :=
    (det_differentiable hdJ).continuousAt.eventually_ne hdet
  have he : B' * J t + B t * V t = -(R t * J t) := by
    ext a b
    have heq : (fun s => V s a b) =ᶠ[𝓝 t] (fun s => (B s * J s) a b) :=
      hnear.mono fun s hs => (congrArg (fun M : M₃ => M a b) (hBJ hs)).symm
    exact ((mul_deriv hdB hJ a b).congr_of_eventuallyEq heq).unique (hV a b)
  have he' : (B' + B t * B t) * J t = -(R t) * J t := by
    rw [add_mul, mul_assoc, hBJ hdet, he, neg_mul]
  have hcancel := congrArg (fun M : M₃ => M * (J t)⁻¹) he'
  simp only [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    mul_one] at hcancel
  exact (hdB i j).congr_deriv (congrArg (fun M : M₃ => M i j) (eq_sub_of_add_eq hcancel))

/-- Timelike Raychaudhuri comparison with the tidal trace retained. -/
theorem expansion_riccati (H : TimelikeJacobiSystem R J V T) (ht : t ∈ Icc 0 T)
    (hdet : (J t).det ≠ 0) :
    DifferentiableAt ℝ (expansion J V) t ∧
      deriv (expansion J V) t ≤ -(expansion J V t) ^ 2 / 3 - (R t).trace := by
  have h : HasDerivAt (expansion J V)
      ((-(R t) - shapeAt J V t * shapeAt J V t).trace) t := by
    change HasDerivAt (fun s => ∑ i : Fin 3, shapeAt J V s i i)
      (∑ i : Fin 3, (-(R t) - shapeAt J V t * shapeAt J V t) i i) t
    exact HasDerivAt.fun_sum (fun i _ => H.shapeAt_deriv ht hdet i i)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv, Matrix.trace_sub, Matrix.trace_neg]
  have htrace := trace_square_ge _ (H.shapeAt_symmetric ht hdet)
  unfold expansion
  linarith

/-- A regular normal Jacobi matrix on the entire closed interval requires
proper time strictly less than the focusing bound. -/
theorem nonfocal_time_lt (H : TimelikeJacobiSystem R J V T) (hT : 0 ≤ T)
    (hexp : (V 0).trace < 0) (hRic : ∀ t ∈ Icc 0 T, 0 ≤ (R t).trace)
    (hdet : ∀ t ∈ Icc 0 T, (J t).det ≠ 0) : T < -3 / (V 0).trace := by
  rw [← H.expansion_zero] at hexp ⊢
  exact riccati_no_extension_past_caustic (by norm_num : (0 : ℝ) < 3) hT
    (fun t ht => (H.expansion_riccati ht (hdet t ht)).1) hexp
    (fun t ht => (H.expansion_riccati ht (hdet t ht)).2.trans (sub_le_self _ (hRic t ht)))

/-- For a unit timelike normal Jacobi system extending to the comparison
time, a nontrivial normal field vanishes at a positive proper time no
later than `3/|θ₀|`, where `θ₀` is the initial expansion. -/
theorem exists_focal (H : TimelikeJacobiSystem R J V T) (hexp : (V 0).trace < 0)
    (hRic : ∀ t ∈ Icc 0 T, 0 ≤ (R t).trace) (hT : -3 / (V 0).trace ≤ T) :
    ∃ t ∈ Ioc 0 (-3 / (V 0).trace), ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ J t *ᵥ w = 0 := by
  let b : ℝ := -3 / (V 0).trace
  have hb : 0 < b := div_pos_of_neg_of_neg (by norm_num) hexp
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hT
  have H' : TimelikeJacobiSystem R J V b :=
    ⟨H.initial, H.shape, fun t ht => H.tidal_symm t (hsub ht),
      fun t ht => H.velocity t (hsub ht), fun t ht => H.equation t (hsub ht)⟩
  have hsing : ∃ t ∈ Icc 0 b, (J t).det = 0 := by
    by_contra! hnone
    exact (H'.nonfocal_time_lt hb.le hexp (fun t ht => hRic t (hsub ht)) hnone).false
  obtain ⟨s, hs, hdet⟩ := hsing
  have hs0 : s ≠ 0 := by
    intro e
    simp [e, H.initial] at hdet
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 hs0.symm, hs.2⟩,
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet⟩

end TimelikeJacobiSystem

/-- The flat isotropic system attains the focusing bound. Its initial
expansion is `-3` and its first singular time is `1`. -/
theorem exists_sharp_system :
    ∃ J V : ℝ → M₃, TimelikeJacobiSystem (fun _ => 0) J V 1 ∧
      (V 0).trace = -3 ∧ (∀ t ∈ Ico 0 1, (J t).det ≠ 0) ∧ (J 1).det = 0 := by
  let J (t : ℝ) : M₃ := (1 - t) • (1 : M₃)
  let V (_ : ℝ) : M₃ := -1
  refine ⟨J, V, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [J]
  · simp [V]
  · simp
  · intro t _ i j
    simpa [J, V, smul_eq_mul, neg_one_mul] using
      (((hasDerivAt_id' t).const_sub 1).mul_const ((1 : M₃) i j))
  · intro t _ i j
    simpa [V] using (hasDerivAt_const t ((-1 : M₃) i j))
  · norm_num [V, Matrix.trace_neg, Matrix.trace_one]
  · intro t ht
    simp [J, sub_ne_zero.mpr ht.2.ne']
  · simp [J]

local notation "V₄" => (Fin 4 → ℝ)
local notation "M₄" => Matrix (Fin 4) (Fin 4) ℝ

/-- The matrix of the tidal endomorphism in the three spatial normal directions. -/
noncomputable def timelikeTidal (g : MetricField 4) (x u : V₄) (E : Fin 3 → V₄) : M₃ :=
  Matrix.of fun i j => g.screenTidal x u (E j) (E i)

theorem timelikeTidal_symmetric (g : MetricField 4) {x : V₄} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) (u : V₄) (E : Fin 3 → V₄) :
    (timelikeTidal g x u E)ᵀ = timelikeTidal g x u E := by
  ext i j
  exact g.screenTidal_symm hx hg u (E i) (E j)

private theorem trace_in_timelike_frame (g : MetricField 4) {x : V₄}
    (hx : x ∈ g.domain) (u : V₄) (E : Fin 3 → V₄) (hu : g.inner x u u = -1)
    (huE : ∀ i, g.inner x u (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (B : M₄) :
    B.trace =
      -g.inner x (fun ρ => ∑ μ, u μ * B μ ρ) u +
      ∑ i, g.inner x (fun ρ => ∑ μ, E i μ * B μ ρ) (E i) := by
  let A : M₄ := Matrix.of (Fin.cases u E)
  let D : M₄ := Matrix.of fun ρ j =>
    (∑ σ, g.val x ρ σ * A j σ) / sigDiag 3 (-1) j
  have hA_zero : A 0 = u := rfl
  have hA_succ (i : Fin 3) : A i.succ = E i := rfl
  have hmul (C : M₄) (i j : Fin 4) :
      (C * D) i j = g.inner x (C i) (A j) / sigDiag 3 (-1) j := by
    simp only [D, Matrix.of_apply, Matrix.mul_apply, MetricField.inner,
      ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hEu (i : Fin 3) : g.inner x (E i) u = 0 :=
    (g.inner_symm hx (E i) u).trans (huE i)
  have hAD : A * D = 1 := by
    ext i j
    rw [hmul, Matrix.one_apply]
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [hA_zero, hu]
    · simp [hA_zero, hA_succ, huE, Ne.symm (Fin.succ_ne_zero b)]
    · simp [hA_zero, hA_succ, hEu]
    · simp [hA_succ, hE]
  have htrace : (A * B * D).trace = B.trace := by
    rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hAD, one_mul]
  have hrow (i : Fin 4) : (A * B) i = fun ρ => ∑ μ, A i μ * B μ ρ := rfl
  rw [← htrace, Matrix.trace, Fin.sum_univ_succ]
  simp only [Matrix.diag_apply, hmul, hrow, hA_zero, hA_succ, sigDiag_zero, sigDiag_succ,
    div_neg, div_one]

/-- The spatial tidal trace of a unit timelike tangent is its Ricci
contraction. Orthonormality and perpendicularity suffice for the frame
to span the normal space. -/
theorem timelikeTidal_trace (g : MetricField 4) {x : V₄}
    (hx : x ∈ g.domain) (u : V₄) (E : Fin 3 → V₄) (hu : g.inner x u u = -1)
    (huE : ∀ i, g.inner x u (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0) :
    (timelikeTidal g x u E).trace = MetricField.contract02 g.ricci x u u := by
  let B : M₄ := Matrix.of fun ρ α => ∑ ν, ∑ σ, g.riemann α ν ρ σ x * u ν * u σ
  have hB (w : V₄) : (fun α => ∑ ρ, w ρ * B ρ α) = g.jacobiVector x u w := by
    ext α
    simp only [B, Matrix.of_apply, MetricField.jacobiVector, MetricField.curvatureOp,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htrace : B.trace = MetricField.contract02 g.ricci x u u := by
    simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, MetricField.contract02,
      MetricField.ricci, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← htrace, trace_in_timelike_frame g hx u E hu huE hE B]
  simp only [hB, g.jacobiVector_self]
  simp [timelikeTidal, Matrix.trace, Matrix.diag_apply, MetricField.screenTidal,
    MetricField.inner]

/-- For a normal Jacobi system in a metric chart, timelike Ricci convergence
along the curve suffices for a focal point by the four-dimensional bound. -/
theorem exists_focal_of_timelikeConvergence (g : MetricField 4)
    {x u : ℝ → V₄} {E : ℝ → Fin 3 → V₄} {J V : ℝ → M₃} {T : ℝ}
    (H : TimelikeJacobiSystem (fun t => timelikeTidal g (x t) (u t) (E t)) J V T)
    (hx : ∀ t ∈ Icc 0 T, x t ∈ g.domain)
    (hu : ∀ t ∈ Icc 0 T, g.inner (x t) (u t) (u t) = -1)
    (huE : ∀ t ∈ Icc 0 T, ∀ i, g.inner (x t) (u t) (E t i) = 0)
    (hE : ∀ t ∈ Icc 0 T, ∀ i j, g.inner (x t) (E t i) (E t j) = if i = j then 1 else 0)
    (hRic : ∀ t ∈ Icc 0 T, 0 ≤ MetricField.contract02 g.ricci (x t) (u t) (u t))
    (hexp : (V 0).trace < 0) (hT : -3 / (V 0).trace ≤ T) :
    ∃ t ∈ Ioc 0 (-3 / (V 0).trace), ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ J t *ᵥ w = 0 := by
  refine H.exists_focal hexp (fun t ht => ?_) hT
  rw [timelikeTidal_trace g (hx t ht) (u t) (E t) (hu t ht) (huE t ht) (hE t ht)]
  exact hRic t ht

end PseudoRiemannian.Hawking
