import PseudoRiemannian.Basic.CovariantDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Geodesics and Killing vector fields

This file develops the theory of geodesics and Killing vector fields for a `MetricField n` in a
coordinate chart:

* **Geodesic equation:** `curveVel`, `curveAcc`, `MetricField.IsGeodesicAt`,
  `MetricField.IsGeodesic`, and `MetricField.curveNormSq`.
* **Affine parametrization:** `MetricField.deriv_curveNormSq_eq_zero` and
  `MetricField.geodesic_normSq_const` — the squared norm `g(γ', γ')` is constant along any
  geodesic.
* **Killing vector fields & conserved quantities:** `MetricField.IsKillingAt`,
  `MetricField.killingInner`, `MetricField.deriv_killingInner_eq_zero`,
  `MetricField.killingInner_const`, and the coordinate-Killing criterion
  `MetricField.coordBasis_isKillingAt`.
-/

namespace PseudoRiemannian

section GeodesicDefs

variable {n : ℕ}

/-- The `μ`-th velocity component `γ'^μ(s)` of a coordinate curve `γ : ℝ → Fin n → ℝ`. -/
noncomputable def curveVel (γ : ℝ → Fin n → ℝ) (μ : Fin n) (s : ℝ) : ℝ :=
  deriv (fun t => γ t μ) s

/-- The `μ`-th acceleration component `γ''^μ(s)` of a coordinate curve `γ : ℝ → Fin n → ℝ`. -/
noncomputable def curveAcc (γ : ℝ → Fin n → ℝ) (μ : Fin n) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (fun t => γ t μ) s

namespace MetricField

variable (g : MetricField n)

/-- A curve `γ : ℝ → Fin n → ℝ` satisfies the geodesic equation at parameter `s`:
`γ''^λ(s) + ∑_{μ,ν} Γ^λ_{μν}(γ s) γ'^μ(s) γ'^ν(s) = 0` for all `λ : Fin n`. -/
def IsGeodesicAt (γ : ℝ → Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ lam : Fin n,
    curveAcc γ lam s +
      ∑ μ : Fin n, ∑ ν : Fin n,
        g.christoffel lam μ ν (γ s) * curveVel γ μ s * curveVel γ ν s = 0

/-- A curve `γ : ℝ → Fin n → ℝ` is a geodesic on a parameter set `I ⊆ ℝ` if it stays in
`g.domain` and satisfies the geodesic equation at every `s ∈ I`. -/
def IsGeodesic (γ : ℝ → Fin n → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, γ s ∈ g.domain ∧ g.IsGeodesicAt γ s

/-- The squared norm `g_{μν}(γ s) γ'^μ(s) γ'^ν(s)` of the tangent vector along `γ` at `s`. -/
noncomputable def curveNormSq (γ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, g.val (γ s) μ ν * curveVel γ μ s * curveVel γ ν s

end MetricField

end GeodesicDefs

section CalculusHelpers

variable {n : ℕ}

/-- Every vector `v : Fin n → ℝ` expands in the standard basis `Pi.single lam 1`. -/
private lemma pi_eq_sum_single (v : Fin n → ℝ) :
    v = ∑ lam : Fin n, v lam • Pi.single (M := fun _ : Fin n => ℝ) lam (1 : ℝ) := by
  ext μ
  simp [Finset.sum_apply, Pi.single_apply]

/-- Swap the first and last indices of a 3-fold sum over `Fin n`. -/
private lemma sum3_swap_13 (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F a b c =
    ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n, F a b c := by
  calc
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_comm

/-- Swap the first and last indices of a 4-fold sum over `Fin n`. -/
private lemma sum4_swap_14 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d =
    ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, F a b c d := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, F a b c d :=
        Finset.sum_congr rfl fun b _ => sum3_swap_13 (fun a c d => F a b c d)
    _ = ∑ d, ∑ b, ∑ c, ∑ a, F a b c d := Finset.sum_comm

/-- Reorder `(a, b, c, d)` to `(c, b, d, a)` in a 4-fold sum over `Fin n`. -/
private lemma sum4_reorder_cbda (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d =
    ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ a : Fin n, F a b c d := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ d, ∑ a, F a b c d := Finset.sum_comm

/-- Chain rule along a coordinate curve: for `f : (Fin n → ℝ) → ℝ` differentiable at `γ s` and
`γ` componentwise differentiable at `s`, `t ↦ f (γ t)` has derivative
`∑ lam, ∂_lam f (γ s) * γ'^lam(s)`. -/
private lemma hasDerivAt_comp_curve {f : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ} {s : ℝ}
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
  conv_rhs => rw [pi_eq_sum_single (fun μ => curveVel γ μ s)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- If `t ↦ γ t μ` is `C^2` at `s`, then `t ↦ γ t μ` is differentiable at `s`. -/
private lemma differentiableAt_coord_of_contDiffAt_two {γ : ℝ → Fin n → ℝ} {s : ℝ} {μ : Fin n}
    (hγ : ContDiffAt ℝ 2 (fun t => γ t μ) s) :
    DifferentiableAt ℝ (fun t => γ t μ) s :=
  hγ.differentiableAt (by norm_num)

/-- If `t ↦ γ t μ` is `C^2` at `s`, then `curveVel γ μ` has derivative `curveAcc γ μ s` at `s`. -/
private lemma hasDerivAt_curveVel {γ : ℝ → Fin n → ℝ} {s : ℝ} {μ : Fin n}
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

/-- A function on a convex subset `I ⊆ ℝ` with vanishing derivative at every point of `I` is
constant on `I`. -/
private lemma const_on_convex_of_hasDerivAt_zero {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ s ∈ I, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    f s₁ = f s₂ := by
  have hle : ‖f s₂ - f s₁‖ ≤ (0 : ℝ) * ‖s₂ - s₁‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs => by simpa using (hf s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ => by simp) hI hs₁ hs₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

end CalculusHelpers

section AffineParametrization

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- Along any geodesic, the derivative of the squared tangent norm `g(γ', γ')` vanishes
(expressed as `HasDerivAt`). -/
theorem hasDerivAt_curveNormSq_zero {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hg : g.IsSmooth 1)
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hx : γ s ∈ g.domain)
    (hgeo : g.IsGeodesicAt γ s) :
    HasDerivAt (g.curveNormSq γ) 0 s := by
  have hγ_diff : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s :=
    fun μ => differentiableAt_coord_of_contDiffAt_two (hγ μ)
  have hterm : ∀ μ ν : Fin n,
      HasDerivAt (fun t => g.val (γ t) μ ν * curveVel γ μ t * curveVel γ ν t)
        ((∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
            curveVel γ μ s * curveVel γ ν s +
          g.val (γ s) μ ν * curveAcc γ μ s * curveVel γ ν s +
          g.val (γ s) μ ν * curveVel γ μ s * curveAcc γ ν s) s := by
    intro μ ν
    have hg_comp : HasDerivAt (fun t => g.val (γ t) μ ν)
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) s :=
      hasDerivAt_comp_curve (g.differentiableAt_val hx le_rfl hg μ ν) hγ_diff
    have hvμ : HasDerivAt (curveVel γ μ) (curveAcc γ μ s) s := hasDerivAt_curveVel (hγ μ)
    have hvν : HasDerivAt (curveVel γ ν) (curveAcc γ ν s) s := hasDerivAt_curveVel (hγ ν)
    have h1 := (hg_comp.fun_mul hvμ).fun_mul hvν
    convert h1 using 1
    ring
  have hsum : HasDerivAt (g.curveNormSq γ)
      (∑ μ : Fin n, ∑ ν : Fin n,
        ((∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
            curveVel γ μ s * curveVel γ ν s +
          g.val (γ s) μ ν * curveAcc γ μ s * curveVel γ ν s +
          g.val (γ s) μ ν * curveVel γ μ s * curveAcc γ ν s)) s := by
    unfold curveNormSq
    exact HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hterm μ ν
  convert hsum using 1
  symm
  have hacc : ∀ ρ : Fin n, curveAcc γ ρ s =
      - ∑ a : Fin n, ∑ b : Fin n,
          g.christoffel ρ a b (γ s) * curveVel γ a s * curveVel γ b s := fun ρ => by
    linarith [hgeo ρ]
  simp_rw [Finset.sum_add_distrib]
  set F1 : Fin n → Fin n → Fin n → Fin n → ℝ := fun ρ ν lam μ =>
    g.christoffel ρ lam μ (γ s) * g.val (γ s) ρ ν *
      curveVel γ lam s * curveVel γ μ s * curveVel γ ν s
  set F2 : Fin n → Fin n → Fin n → Fin n → ℝ := fun μ ρ lam ν =>
    g.christoffel ρ lam ν (γ s) * g.val (γ s) μ ρ *
      curveVel γ lam s * curveVel γ μ s * curveVel γ ν s
  have hdg :
      ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
          curveVel γ μ s * curveVel γ ν s =
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, F1 ρ ν lam μ) +
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, F2 μ ρ lam ν) := by
    have hstep : ∀ μ ν : Fin n,
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
          curveVel γ μ s * curveVel γ ν s =
        (∑ lam : Fin n, ∑ ρ : Fin n, F1 ρ ν lam μ) +
        (∑ lam : Fin n, ∑ ρ : Fin n, F2 μ ρ lam ν) := by
      intro μ ν
      simp_rw [g.partialDeriv_val_eq_christoffel hx, add_mul, Finset.sum_add_distrib, add_mul,
        Finset.sum_mul]
      rfl
    simp_rw [hstep, Finset.sum_add_distrib]
  have ha1 :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val (γ s) μ ν * curveAcc γ μ s * curveVel γ ν s =
      -(∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, F1 ρ ν lam μ) := by
    have hstep : ∀ ρ ν : Fin n,
        g.val (γ s) ρ ν * curveAcc γ ρ s * curveVel γ ν s =
        -(∑ lam : Fin n, ∑ μ : Fin n, F1 ρ ν lam μ) := by
      intro ρ ν
      rw [hacc ρ]
      simp_rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
      dsimp only [F1]; ring
    simp_rw [hstep, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (sum4_swap_14 F1)
  have ha2 :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val (γ s) μ ν * curveVel γ μ s * curveAcc γ ν s =
      -(∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, F2 μ ρ lam ν) := by
    have hstep : ∀ μ ρ : Fin n,
        g.val (γ s) μ ρ * curveVel γ μ s * curveAcc γ ρ s =
        -(∑ lam : Fin n, ∑ ν : Fin n, F2 μ ρ lam ν) := by
      intro μ ρ
      rw [hacc ρ]
      simp_rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [F2]; ring
    simp_rw [hstep, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => sum3_swap_13 (F2 μ))
  rw [hdg, ha1, ha2]
  ring

/-- Along any geodesic, `deriv (g.curveNormSq γ) s = 0` (affine parametrization). -/
theorem deriv_curveNormSq_eq_zero {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hg : g.IsSmooth 1)
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hx : γ s ∈ g.domain)
    (hgeo : g.IsGeodesicAt γ s) :
    deriv (g.curveNormSq γ) s = 0 :=
  (g.hasDerivAt_curveNormSq_zero hg hγ hx hgeo).deriv

/-- Along any geodesic on a convex interval `I ⊆ ℝ`, the squared tangent norm `g(γ', γ')` is
constant. -/
theorem geodesic_normSq_const {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hg : g.IsSmooth 1)
    (hγ : ∀ s ∈ I, ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hgeo : g.IsGeodesic γ I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    g.curveNormSq γ s₁ = g.curveNormSq γ s₂ :=
  const_on_convex_of_hasDerivAt_zero hI
    (fun s hs => g.hasDerivAt_curveNormSq_zero hg (hγ s hs) (hgeo s hs).1 (hgeo s hs).2)
    hs₁ hs₂

end MetricField

end AffineParametrization

section KillingVectors

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-- A vector field `K` satisfies Killing's equation at `x`:
`∇_μ K_ν + ∇_ν K_μ = 0`, written in terms of the contravariant components `K^α` as
`(∑ α, g_{να} ∇_μ K^α) + (∑ α, g_{μα} ∇_ν K^α) = 0`. -/
def IsKillingAt (K : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∀ μ ν : Fin n,
    (∑ α : Fin n, g.val x ν α * g.covDerivVector K μ α x) +
    (∑ α : Fin n, g.val x μ α * g.covDerivVector K ν α x) = 0

/-- The inner product `g(K, γ') = ∑_{μ,ν} g_{μν}(γ s) K^μ(γ s) γ'^ν(s)` along a curve `γ`. -/
noncomputable def killingInner (K : (Fin n → ℝ) → (Fin n → ℝ))
    (γ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, g.val (γ s) μ ν * K (γ s) μ * curveVel γ ν s

/-- Along a geodesic, the derivative of `g(K, γ')` vanishes at any point where `K` is Killing
(expressed as `HasDerivAt`). -/
theorem hasDerivAt_killingInner_zero {K : (Fin n → ℝ) → (Fin n → ℝ)}
    {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hg : g.IsSmooth 1)
    (hK : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => K y μ) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hx : γ s ∈ g.domain)
    (hKill : g.IsKillingAt K (γ s))
    (hgeo : g.IsGeodesicAt γ s) :
    HasDerivAt (g.killingInner K γ) 0 s := by
  have hγ_diff : ∀ μ : Fin n, DifferentiableAt ℝ (fun t => γ t μ) s :=
    fun μ => differentiableAt_coord_of_contDiffAt_two (hγ μ)
  have hterm : ∀ μ ν : Fin n,
      HasDerivAt (fun t => g.val (γ t) μ ν * K (γ t) μ * curveVel γ ν t)
        ((∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
            K (γ s) μ * curveVel γ ν s +
          g.val (γ s) μ ν *
            (∑ lam : Fin n, partialDeriv lam (fun y => K y μ) (γ s) * curveVel γ lam s) *
            curveVel γ ν s +
          g.val (γ s) μ ν * K (γ s) μ * curveAcc γ ν s) s := by
    intro μ ν
    have hg_comp : HasDerivAt (fun t => g.val (γ t) μ ν)
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) s :=
      hasDerivAt_comp_curve (g.differentiableAt_val hx le_rfl hg μ ν) hγ_diff
    have hK_comp : HasDerivAt (fun t => K (γ t) μ)
        (∑ lam : Fin n, partialDeriv lam (fun y => K y μ) (γ s) * curveVel γ lam s) s :=
      hasDerivAt_comp_curve (hK μ) hγ_diff
    have hvν : HasDerivAt (curveVel γ ν) (curveAcc γ ν s) s := hasDerivAt_curveVel (hγ ν)
    have h1 := (hg_comp.fun_mul hK_comp).fun_mul hvν
    convert h1 using 1
    ring
  have hsum : HasDerivAt (g.killingInner K γ)
      (∑ μ : Fin n, ∑ ν : Fin n,
        ((∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
            K (γ s) μ * curveVel γ ν s +
          g.val (γ s) μ ν *
            (∑ lam : Fin n, partialDeriv lam (fun y => K y μ) (γ s) * curveVel γ lam s) *
            curveVel γ ν s +
          g.val (γ s) μ ν * K (γ s) μ * curveAcc γ ν s)) s := by
    unfold killingInner
    exact HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hterm μ ν
  convert hsum using 1
  symm
  have hacc : ∀ ρ : Fin n, curveAcc γ ρ s =
      - ∑ a : Fin n, ∑ b : Fin n,
          g.christoffel ρ a b (γ s) * curveVel γ a s * curveVel γ b s := fun ρ => by
    linarith [hgeo ρ]
  simp_rw [Finset.sum_add_distrib]
  set G1 : Fin n → Fin n → Fin n → Fin n → ℝ := fun μ ν lam ρ =>
    g.val (γ s) ν ρ * g.christoffel ρ lam μ (γ s) * K (γ s) μ *
      curveVel γ lam s * curveVel γ ν s
  set G2 : Fin n → Fin n → Fin n → Fin n → ℝ := fun μ ρ lam ν =>
    g.christoffel ρ lam ν (γ s) * g.val (γ s) μ ρ *
      curveVel γ lam s * K (γ s) μ * curveVel γ ν s
  set P : Fin n → Fin n → Fin n → ℝ := fun α ν lam =>
    g.val (γ s) ν α * partialDeriv lam (fun y => K y α) (γ s) *
      curveVel γ lam s * curveVel γ ν s
  -- Expand ∂_lam g_{μν} via metric compatibility
  have hdg :
      ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
          K (γ s) μ * curveVel γ ν s =
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, G1 μ ν lam ρ) +
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, G2 μ ρ lam ν) := by
    have hstep : ∀ μ ν : Fin n,
        (∑ lam : Fin n, partialDeriv lam (fun y => g.val y μ ν) (γ s) * curveVel γ lam s) *
          K (γ s) μ * curveVel γ ν s =
        (∑ lam : Fin n, ∑ ρ : Fin n, G1 μ ν lam ρ) +
        (∑ lam : Fin n, ∑ ρ : Fin n, G2 μ ρ lam ν) := by
      intro μ ν
      simp_rw [g.partialDeriv_val_eq_christoffel hx, add_mul, Finset.sum_add_distrib, add_mul,
        Finset.sum_mul]
      refine congrArg₂ HAdd.hAdd ?_ rfl
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ρ _ => ?_
      dsimp only [G1]; rw [g.symm_apply hx ρ ν]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
  -- The acceleration term cancels the second part of hdg
  have ha :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val (γ s) μ ν * K (γ s) μ * curveAcc γ ν s =
      -(∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, G2 μ ρ lam ν) := by
    have hstep : ∀ μ ρ : Fin n,
        g.val (γ s) μ ρ * K (γ s) μ * curveAcc γ ρ s =
        -(∑ lam : Fin n, ∑ ν : Fin n, G2 μ ρ lam ν) := by
      intro μ ρ
      rw [hacc ρ]
      simp_rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [G2]; ring
    simp_rw [hstep, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => sum3_swap_13 (G2 μ))
  -- Combine the remaining two terms into ∑_{lam,ν} (∑_α g_{να} ∇_lam K^α) v^lam v^ν
  have hcov :
      (∑ μ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, G1 μ ν lam ρ) +
      (∑ μ : Fin n, ∑ ν : Fin n,
        g.val (γ s) μ ν *
          (∑ lam : Fin n, partialDeriv lam (fun y => K y μ) (γ s) * curveVel γ lam s) *
          curveVel γ ν s) =
      ∑ lam : Fin n, ∑ ν : Fin n,
        (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
          curveVel γ lam s * curveVel γ ν s := by
    have hrhs :
        ∑ lam : Fin n, ∑ ν : Fin n,
          (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
            curveVel γ lam s * curveVel γ ν s =
        (∑ lam : Fin n, ∑ ν : Fin n, ∑ α : Fin n, P α ν lam) +
        (∑ lam : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ σ : Fin n, G1 σ ν lam α) := by
      have h1 : ∀ lam ν : Fin n,
          (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
            curveVel γ lam s * curveVel γ ν s =
          (∑ α : Fin n, P α ν lam) +
          (∑ α : Fin n, ∑ σ : Fin n, G1 σ ν lam α) := by
        intro lam ν
        unfold covDerivVector
        simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum,
          Finset.sum_mul]
        refine congrArg₂ HAdd.hAdd rfl ?_
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
        dsimp only [G1]; ring
      simp_rw [h1, Finset.sum_add_distrib]
    have hP_lhs :
        ∑ α : Fin n, ∑ ν : Fin n,
          g.val (γ s) α ν *
            (∑ lam : Fin n, partialDeriv lam (fun y => K y α) (γ s) * curveVel γ lam s) *
            curveVel γ ν s =
        ∑ α : Fin n, ∑ ν : Fin n, ∑ lam : Fin n, P α ν lam := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ => ?_
      dsimp only [P]; rw [g.symm_apply hx α ν]; ring
    rw [hrhs, hP_lhs, add_comm]
    exact congrArg₂ HAdd.hAdd (sum3_swap_13 P) (sum4_reorder_cbda G1)
  -- Antisymmetry from Killing's equation forces the quadratic form to vanish
  have hkill_sum :
      ∑ lam : Fin n, ∑ ν : Fin n,
        (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
          curveVel γ lam s * curveVel γ ν s = 0 := by
    set S := ∑ lam : Fin n, ∑ ν : Fin n,
        (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
          curveVel γ lam s * curveVel γ ν s
    have hswap : S = ∑ lam : Fin n, ∑ ν : Fin n,
        (∑ α : Fin n, g.val (γ s) lam α * g.covDerivVector K ν α (γ s)) *
          curveVel γ lam s * curveVel γ ν s := by
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ => by ring
    have h2S : S + S = 0 := by
      conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n)))]
      calc
        S + S = (∑ lam : Fin n, ∑ ν : Fin n,
            (∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) *
              curveVel γ lam s * curveVel γ ν s) +
          (∑ lam : Fin n, ∑ ν : Fin n,
            (∑ α : Fin n, g.val (γ s) lam α * g.covDerivVector K ν α (γ s)) *
              curveVel γ lam s * curveVel γ ν s) := by rw [← hswap]
        _ = ∑ lam : Fin n, ∑ ν : Fin n,
            ((∑ α : Fin n, g.val (γ s) ν α * g.covDerivVector K lam α (γ s)) +
             (∑ α : Fin n, g.val (γ s) lam α * g.covDerivVector K ν α (γ s))) *
              curveVel γ lam s * curveVel γ ν s := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ lam : Fin n, ∑ _ν : Fin n, (0 : ℝ) := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hKill lam ν]; ring
        _ = ∑ _lam : Fin n, (0 : ℝ) := Finset.sum_congr rfl fun _ _ => Finset.sum_const_zero
    linarith
  rw [hdg, ha]
  linarith [hcov, hkill_sum]

/-- Along a geodesic, `deriv (g.killingInner K γ) s = 0` at any point where `K` is Killing. -/
theorem deriv_killingInner_eq_zero {K : (Fin n → ℝ) → (Fin n → ℝ)}
    {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hg : g.IsSmooth 1)
    (hK : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => K y μ) (γ s))
    (hγ : ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hx : γ s ∈ g.domain)
    (hKill : g.IsKillingAt K (γ s))
    (hgeo : g.IsGeodesicAt γ s) :
    deriv (g.killingInner K γ) s = 0 :=
  (g.hasDerivAt_killingInner_zero hg hK hγ hx hKill hgeo).deriv

/-- Along a geodesic on a convex interval `I ⊆ ℝ`, `g(K, γ')` is constant whenever `K` is a
Killing vector field along `γ`. -/
theorem killingInner_const {K : (Fin n → ℝ) → (Fin n → ℝ)}
    {γ : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hg : g.IsSmooth 1)
    (hK : ∀ s ∈ I, ∀ μ : Fin n, DifferentiableAt ℝ (fun y => K y μ) (γ s))
    (hγ : ∀ s ∈ I, ∀ μ : Fin n, ContDiffAt ℝ 2 (fun t => γ t μ) s)
    (hKill : ∀ s ∈ I, g.IsKillingAt K (γ s))
    (hgeo : g.IsGeodesic γ I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) :
    g.killingInner K γ s₁ = g.killingInner K γ s₂ :=
  const_on_convex_of_hasDerivAt_zero hI
    (fun s hs => g.hasDerivAt_killingInner_zero hg (hK s hs) (hγ s hs)
      (hgeo s hs).1 (hKill s hs) (hgeo s hs).2)
    hs₁ hs₂

/-- Coordinate-Killing criterion: if all metric components have vanishing `ρ`-th partial
derivative at `x ∈ g.domain`, then the coordinate basis vector field `∂_ρ = Pi.single ρ 1`
satisfies Killing's equation at `x`. -/
theorem coordBasis_isKillingAt {x : Fin n → ℝ} (hx : x ∈ g.domain) (ρ : Fin n)
    (hzero : ∀ μ ν : Fin n, partialDeriv ρ (fun y => g.val y μ ν) x = 0) :
    g.IsKillingAt (fun _ => Pi.single (M := fun _ : Fin n => ℝ) ρ 1) x := by
  intro μ ν
  have hcov : ∀ a b : Fin n,
      g.covDerivVector (fun _ => Pi.single (M := fun _ : Fin n => ℝ) ρ 1) a b x =
        g.christoffel b a ρ x := by
    intro a b
    unfold covDerivVector
    rw [partialDeriv_const, zero_add]
    simp [Pi.single_apply]
  simp_rw [hcov, g.sum_val_mul_christoffel hx]
  rw [g.christoffelLower_symm hx ν μ ρ, g.christoffelLower_symm hx μ ν ρ,
      g.christoffelLower_add_swap hx ρ ν μ, hzero ν μ]

end MetricField

end KillingVectors

end PseudoRiemannian
