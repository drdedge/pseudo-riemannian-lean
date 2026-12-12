import PseudoRiemannian.Basic.Geodesic

/-!
# Killing tensors and quadratic first integrals of geodesics

This file introduces rank-2 Killing tensors for a `MetricField n` in a coordinate chart and proves
that every Killing tensor yields a quadratic first integral of the affinely parametrised geodesic
flow.

* `MetricField.IsKillingTensorAt g K x`: the cyclic Killing equation
  `∇_a K_{bc} + ∇_b K_{ca} + ∇_c K_{ab} = 0` at `x` (for symmetric `K` this is `∇_(a K_bc) = 0`).
* `MetricField.killingTensorInner g K γ s = K_{ab}(γ s) γ'^a(s) γ'^b(s)`.
* `MetricField.hasDerivAt_killingTensorInner_eq_cubic`: along a geodesic the derivative of
  `K(γ', γ')` is the cubic form `(∇_c K_{ab}) γ'^c γ'^a γ'^b` (no Killing hypothesis).
* `MetricField.killingTensorInner_const`: a Killing tensor gives a conserved quantity along any
  geodesic on a convex parameter interval.
* `MetricField.isKillingTensorAt_metric`: the metric itself is a Killing tensor (its first integral
  is `g(γ', γ')`).

No symmetry of `K` is required anywhere: only the symmetric part of `K` enters `K(γ', γ')`.
For a non-symmetric `K` the cyclic condition says that the symmetric part is Killing and the
antisymmetric part is closed, which is stronger than conservation of `K(γ', γ')` needs.
-/

namespace PseudoRiemannian

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Killing's equation for a `(0, 2)` tensor field `K` at `x`, in cyclic form:
`∇_a K_{bc} + ∇_b K_{ca} + ∇_c K_{ab} = 0` for all `a b c`. For symmetric `K` this is the
standard condition `∇_(a K_{bc}) = 0`. -/
def IsKillingTensorAt (K : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ a b c : Fin n,
    g.covDerivTensor02 K a b c x + g.covDerivTensor02 K b c a x +
      g.covDerivTensor02 K c a b x = 0

/-- The quadratic quantity `K_{ab}(γ s) γ'^a(s) γ'^b(s)` along a coordinate curve `γ`. -/
noncomputable def killingTensorInner (K : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (γ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, K (γ s) a b * curveVel γ a s * curveVel γ b s

end MetricField

section Helpers

variable {n : ℕ}

private lemma pi_eq_sum_single' (v : Fin n → ℝ) :
    v = ∑ lam : Fin n, v lam • Pi.single (M := fun _ : Fin n => ℝ) lam (1 : ℝ) := by
  ext μ
  simp [Finset.sum_apply, Pi.single_apply]

/-- Chain rule along a coordinate curve. -/
lemma hasDerivAt_comp_curve' {f : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (γ s))
    (hγ : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s) :
    HasDerivAt (fun t => f (γ t))
      (∑ lam : Fin n, partialDeriv lam f (γ s) * curveVel γ lam s) s := by
  have hpi : HasFDerivAt γ (ContinuousLinearMap.pi fun μ =>
      ContinuousLinearMap.toSpanSingleton ℝ (curveVel γ μ s)) s :=
    hasFDerivAt_pi.mpr fun μ => (hγ μ).hasDerivAt.hasFDerivAt
  have hγ_deriv : HasDerivAt γ (fun μ => curveVel γ μ s) s := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hpi using 1
    ext t
    simp
  have hcomp : HasDerivAt (fun t => f (γ t))
      (fderiv ℝ f (γ s) (fun μ => curveVel γ μ s)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hγ_deriv
  convert hcomp using 1
  conv_rhs => rw [pi_eq_sum_single' (fun μ => curveVel γ μ s)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- If `t ↦ γ t μ` is `C^2` at `s`, then `curveVel γ μ` has derivative `curveAcc γ μ s` at `s`. -/
lemma hasDerivAt_curveVel' {γ : ℝ → Fin n → ℝ} {s : ℝ} {μ : Fin n}
    (hγ : ContDiffAt ℝ 2 (fun t => γ t μ) s) :
    HasDerivAt (curveVel γ μ) (curveAcc γ μ s) s := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun t => γ t μ)) s :=
    hγ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h1 : ContDiffAt ℝ 1 (deriv (fun t => γ t μ)) s := by
    have heq : deriv (fun t => γ t μ) = fun t => fderiv ℝ (fun u => γ u μ) t 1 := by
      ext t; rfl
    rw [heq]
    exact hfd.clm_apply contDiffAt_const
  have hdiff : DifferentiableAt ℝ (deriv (fun t => γ t μ)) s :=
    h1.differentiableAt one_ne_zero
  have hacc : curveAcc γ μ s = deriv (deriv (fun t => γ t μ)) s := by
    simp [curveAcc, iteratedDeriv_succ]
  rw [hacc]
  exact hdiff.hasDerivAt

/-- A function with vanishing derivative on a convex set is constant there. -/
lemma const_on_convex_of_hasDerivAt_zero' {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  have hle : ‖f s₂ - f s₁‖ ≤ (0 : ℝ) * ‖s₂ - s₁‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs => by simpa using (hf s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ => by simp) hI hs₁ hs₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Cyclic relabelling of a triple sum over `Fin n`. -/
private lemma sum3_cycle (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F a b c =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F b c a := by
  calc
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- Contracting a three-index array with `v ⊗ v ⊗ v` is invariant under cyclic relabelling. -/
private lemma cubic_cycle (T : Fin n → Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, T b c a * v a * v b * v c =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, T a b c * v a * v b * v c := by
  rw [sum3_cycle (fun a b c => T a b c * v a * v b * v c)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- Pure index algebra behind the quadratic first integral: with `acc^ρ = -Γ^ρ_{μν} v^μ v^ν`,
the derivative of `K_{ab} v^a v^b` equals the cubic form of `∇_c K_{ab}`. -/
private lemma cubic_covDeriv_identity (dK Γ : Fin n → Fin n → Fin n → ℝ) (k : Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) :
    ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (dK c a b - ∑ ρ : Fin n, Γ ρ c a * k ρ b - ∑ ρ : Fin n, Γ ρ c b * k a ρ) *
        v c * v a * v b =
    ∑ a : Fin n, ∑ b : Fin n,
      ((∑ c : Fin n, dK c a b * v c) * v a * v b +
        k a b * (-∑ μ : Fin n, ∑ ν : Fin n, Γ a μ ν * v μ * v ν) * v b +
        k a b * v a * (-∑ μ : Fin n, ∑ ν : Fin n, Γ b μ ν * v μ * v ν)) := by
  have hL : ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (dK c a b - ∑ ρ : Fin n, Γ ρ c a * k ρ b - ∑ ρ : Fin n, Γ ρ c b * k a ρ) *
        v c * v a * v b =
      (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, dK c a b * v c * v a * v b) -
      (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
        Γ ρ c a * k ρ b * v c * v a * v b) -
      (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
        Γ ρ c b * k a ρ * v c * v a * v b) := by
    simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  have hR : ∀ a b : Fin n,
      (∑ c : Fin n, dK c a b * v c) * v a * v b +
        k a b * (-∑ μ : Fin n, ∑ ν : Fin n, Γ a μ ν * v μ * v ν) * v b +
        k a b * v a * (-∑ μ : Fin n, ∑ ν : Fin n, Γ b μ ν * v μ * v ν) =
      (∑ c : Fin n, dK c a b * v c * v a * v b) -
        (∑ μ : Fin n, ∑ ν : Fin n, k a b * (Γ a μ ν * v μ * v ν) * v b) -
        (∑ μ : Fin n, ∑ ν : Fin n, k a b * v a * (Γ b μ ν * v μ * v ν)) := by
    intro a b
    simp only [Finset.sum_mul, Finset.mul_sum, mul_neg, neg_mul]
    ring
  rw [hL]
  simp_rw [hR, Finset.sum_sub_distrib]
  have hA : ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, dK c a b * v c * v a * v b =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, dK c a b * v c * v a * v b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hB : ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
        Γ ρ c a * k ρ b * v c * v a * v b =
      ∑ a : Fin n, ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        k a b * (Γ a μ ν * v μ * v ν) * v b := by
    calc
      ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n, Γ ρ c a * k ρ b * v c * v a * v b
          = ∑ c : Fin n, ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              Γ ρ c a * k ρ b * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Fin n, ∑ ρ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              Γ ρ c a * k ρ b * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              Γ ρ c a * k ρ b * v c * v a * v b := Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n,
              Γ ρ c a * k ρ b * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ρ : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n,
              Γ ρ c a * k ρ b * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
            k a b * (Γ a μ ν * v μ * v ν) * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hC : ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
        Γ ρ c b * k a ρ * v c * v a * v b =
      ∑ a : Fin n, ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
        k a b * v a * (Γ b μ ν * v μ * v ν) := by
    calc
      ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n, Γ ρ c b * k a ρ * v c * v a * v b
          = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ ρ : Fin n,
              Γ ρ c b * k a ρ * v c * v a * v b := Finset.sum_comm
      _ = ∑ a : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, ∑ b : Fin n,
              Γ ρ c b * k a ρ * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ ρ : Fin n, ∑ c : Fin n, ∑ b : Fin n,
              Γ ρ c b * k a ρ * v c * v a * v b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
            k a b * v a * (Γ b μ ν * v μ * v ν) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hA, hB, hC]

end Helpers

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- **Derivative of a quadratic quantity along a geodesic.** For any `(0, 2)` tensor field `K`
differentiable at `γ s`, along a geodesic that is `C^2` at `s`,
`d/ds (K_{ab} γ'^a γ'^b) = (∇_c K_{ab}) γ'^c γ'^a γ'^b`. -/
theorem hasDerivAt_killingTensorInner_eq_cubic {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hK : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : g.IsGeodesicAt γ s) :
    HasDerivAt (killingTensorInner K γ)
      (∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        g.covDerivTensor02 K c a b (γ s) * curveVel γ c s * curveVel γ a s *
          curveVel γ b s) s := by
  have hγd : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s :=
    fun μ => (hγ μ).differentiableAt (by norm_num)
  have hacc : ∀ ρ : Fin n, curveAcc γ ρ s =
      -∑ μ : Fin n, ∑ ν : Fin n, g.christoffel ρ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s :=
    fun ρ => by linarith [hgeo ρ]
  have hterm : ∀ a b : Fin n,
      HasDerivAt (fun t => K (γ t) a b * curveVel γ a t * curveVel γ b t)
        ((∑ c : Fin n, partialDeriv c (fun y => K y a b) (γ s) * curveVel γ c s) *
            curveVel γ a s * curveVel γ b s +
          K (γ s) a b * curveAcc γ a s * curveVel γ b s +
          K (γ s) a b * curveVel γ a s * curveAcc γ b s) s := by
    intro a b
    have h1 := hasDerivAt_comp_curve' (hK a b) hγd
    have h2 := ((h1.fun_mul (hasDerivAt_curveVel' (hγ a))).fun_mul
      (hasDerivAt_curveVel' (hγ b)))
    convert h2 using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b
  have hQ : killingTensorInner K γ =
      fun t => ∑ a : Fin n, ∑ b : Fin n, K (γ t) a b * curveVel γ a t * curveVel γ b t := rfl
  rw [hQ]
  convert hsum using 1
  simp only [hacc]
  unfold covDerivTensor02
  exact cubic_covDeriv_identity (fun c a b => partialDeriv c (fun y => K y a b) (γ s))
    (fun ρ μ ν => g.christoffel ρ μ ν (γ s)) (fun a b => K (γ s) a b)
    (fun μ => curveVel γ μ s)

/-- **Derivative of a quadratic quantity along a forced curve.** If
`γ''^ρ + Γ^ρ_{μν} γ'^μ γ'^ν = f^ρ` at `s` (e.g. the Lorentz force), then
`d/ds (K_{ab} γ'^a γ'^b) = (∇_c K_{ab}) γ'^c γ'^a γ'^b + K_{ab} (f^a γ'^b + γ'^a f^b)`. -/
theorem hasDerivAt_killingTensorInner_eq_cubic_add_force
    {K : (Fin n → ℝ) → Fin n → Fin n → ℝ} {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hK : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s) (f : Fin n → ℝ)
    (hforce : ∀ ρ : Fin n, curveAcc γ ρ s +
      ∑ μ : Fin n, ∑ ν : Fin n, g.christoffel ρ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s =
        f ρ) :
    HasDerivAt (killingTensorInner K γ)
      ((∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        g.covDerivTensor02 K c a b (γ s) * curveVel γ c s * curveVel γ a s *
          curveVel γ b s) +
        ∑ a : Fin n, ∑ b : Fin n,
          K (γ s) a b * (f a * curveVel γ b s + curveVel γ a s * f b)) s := by
  have hγd : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s :=
    fun μ => (hγ μ).differentiableAt (by norm_num)
  have hacc : ∀ ρ : Fin n, curveAcc γ ρ s =
      -∑ μ : Fin n, ∑ ν : Fin n, g.christoffel ρ μ ν (γ s) * curveVel γ μ s * curveVel γ ν s +
        f ρ :=
    fun ρ => by linarith [hforce ρ]
  have hterm : ∀ a b : Fin n,
      HasDerivAt (fun t => K (γ t) a b * curveVel γ a t * curveVel γ b t)
        ((∑ c : Fin n, partialDeriv c (fun y => K y a b) (γ s) * curveVel γ c s) *
            curveVel γ a s * curveVel γ b s +
          K (γ s) a b * curveAcc γ a s * curveVel γ b s +
          K (γ s) a b * curveVel γ a s * curveAcc γ b s) s := by
    intro a b
    have h1 := hasDerivAt_comp_curve' (hK a b) hγd
    have h2 := ((h1.fun_mul (hasDerivAt_curveVel' (hγ a))).fun_mul
      (hasDerivAt_curveVel' (hγ b)))
    convert h2 using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b
  have hQ : killingTensorInner K γ =
      fun t => ∑ a : Fin n, ∑ b : Fin n, K (γ t) a b * curveVel γ a t * curveVel γ b t := rfl
  rw [hQ]
  convert hsum using 1
  simp only [hacc]
  unfold covDerivTensor02
  have key := cubic_covDeriv_identity (fun c a b => partialDeriv c (fun y => K y a b) (γ s))
    (fun ρ μ ν => g.christoffel ρ μ ν (γ s)) (fun a b => K (γ s) a b)
    (fun μ => curveVel γ μ s)
  beta_reduce at key
  rw [key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- At a point where `K` satisfies Killing's equation, the cubic form
`(∇_c K_{ab}) v^c v^a v^b` vanishes for every vector `v`. -/
theorem cubic_covDeriv_eq_zero_of_isKillingTensorAt {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hKill : g.IsKillingTensorAt K x) (v : Fin n → ℝ) :
    ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      g.covDerivTensor02 K c a b x * v c * v a * v b = 0 := by
  set T : Fin n → Fin n → Fin n → ℝ := fun c a b => g.covDerivTensor02 K c a b x with hT
  have h1 := cubic_cycle T v
  have h2 := cubic_cycle (fun c a b => T b c a) v
  have h3 : ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (T c a b + T a b c + T b c a) * v c * v a * v b = 0 := by
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    have := hKill c a b
    simp only [hT]
    rw [this]
    ring
  simp only [add_mul, Finset.sum_add_distrib] at h3
  change ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, T c a b * v c * v a * v b = 0
  linarith

/-- **Quadratic first integral.** If `K` is a Killing tensor at `γ s` and `γ` is a geodesic that is
`C^2` at `s`, then `d/ds (K_{ab} γ'^a γ'^b) = 0`. -/
theorem hasDerivAt_killingTensorInner_zero {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hK : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hKill : g.IsKillingTensorAt K (γ s))
    (hgeo : g.IsGeodesicAt γ s) :
    HasDerivAt (killingTensorInner K γ) 0 s := by
  have h := g.hasDerivAt_killingTensorInner_eq_cubic hK hγ hgeo
  rwa [g.cubic_covDeriv_eq_zero_of_isKillingTensorAt hKill (fun μ => curveVel γ μ s)] at h

/-- **Conservation of the Killing-tensor quantity.** Along a geodesic on a convex parameter set
`I`, `K_{ab} γ'^a γ'^b` is constant whenever `K` is a Killing tensor along `γ`. -/
theorem killingTensorInner_const {K : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hK : ∀ s ∈ I, ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) (γ s))
    (hγ : ∀ s ∈ I, ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hKill : ∀ s ∈ I, g.IsKillingTensorAt K (γ s))
    (hgeo : g.IsGeodesic γ I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    killingTensorInner K γ s₁ = killingTensorInner K γ s₂ :=
  const_on_convex_of_hasDerivAt_zero' hI
    (fun s hs => g.hasDerivAt_killingTensorInner_zero (hK s hs) (hγ s hs) (hKill s hs)
      (hgeo s hs).2) hs₁ hs₂

/-- The metric is a Killing tensor (its quadratic first integral is `g(γ', γ')`). -/
theorem isKillingTensorAt_metric {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.IsKillingTensorAt (fun y a b => g.val y a b) x := by
  intro a b c
  rw [g.covDerivTensor02_metric hx, g.covDerivTensor02_metric hx, g.covDerivTensor02_metric hx]
  ring

/-- Killing tensors at a point form a real vector space: closure under linear combinations. -/
theorem IsKillingTensorAt.add_smul {K L : (Fin n → ℝ) → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hK : g.IsKillingTensorAt K x) (hL : g.IsKillingTensorAt L x)
    (hKd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => K y a b) x)
    (hLd : ∀ a b : Fin n, DifferentiableAt ℝ (fun y => L y a b) x) (α β : ℝ) :
    g.IsKillingTensorAt (fun y a b => α * K y a b + β * L y a b) x := by
  have hlin : ∀ c a b : Fin n,
      g.covDerivTensor02 (fun y a b => α * K y a b + β * L y a b) c a b x =
        α * g.covDerivTensor02 K c a b x + β * g.covDerivTensor02 L c a b x := by
    intro c a b
    unfold covDerivTensor02
    rw [partialDeriv_add c ((hKd a b).const_mul α) ((hLd a b).const_mul β),
      partialDeriv_const_mul c α (hKd a b), partialDeriv_const_mul c β (hLd a b)]
    have e1 : ∀ ρ : Fin n, g.christoffel ρ c a x * (α * K x ρ b) =
        α * (g.christoffel ρ c a x * K x ρ b) := fun ρ => by ring
    have e2 : ∀ ρ : Fin n, g.christoffel ρ c a x * (β * L x ρ b) =
        β * (g.christoffel ρ c a x * L x ρ b) := fun ρ => by ring
    have e3 : ∀ ρ : Fin n, g.christoffel ρ c b x * (α * K x a ρ) =
        α * (g.christoffel ρ c b x * K x a ρ) := fun ρ => by ring
    have e4 : ∀ ρ : Fin n, g.christoffel ρ c b x * (β * L x a ρ) =
        β * (g.christoffel ρ c b x * L x a ρ) := fun ρ => by ring
    simp only [mul_add, Finset.sum_add_distrib, e1, e2, e3, e4, ← Finset.mul_sum]
    ring
  intro a b c
  rw [hlin, hlin, hlin]
  have h1 := hK a b c
  have h2 := hL a b c
  linear_combination α * h1 + β * h2

end MetricField

end PseudoRiemannian