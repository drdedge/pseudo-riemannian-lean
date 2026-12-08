import PseudoRiemannian.Hypersurface.LevelSet.GaussWeingarten

/-!
# General Gauss and Codazzi equations for level-set hypersurfaces

This file proves the Ricci commutator identity along `Σ` (`ambientCovDerivAlong_comm`), its
adapted-frame expansion (`ambientCovDerivAlong_tangent_comm_frame`), and the general Gauss and
Codazzi equations (`gauss_equation`, `codazzi_equation`) without assuming Gaussian normal
coordinates.
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace LevelSetHypersurface

variable {m : ℕ} {s : ℝ} (ls : LevelSetHypersurface m s)

section GaussCodazzi

/-- **Ricci commutator identity** along `Σ`: for any `C^2` vector field `V` along `Σ`,
`(D_k (D_l V) - D_l (D_k V))^α = ∑ ν ρ σ, R^α_{νρσ}(ι y) V^ν(y) e_k^ρ(y) e_l^σ(y)`. -/
theorem ambientCovDerivAlong_comm {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 2)
    {V : (Fin m → ℝ) → Fin (m + 1) → ℝ}
    (hV : ∀ α, ContDiffOn ℝ 2 (fun z => V z α) ls.sliceDomain)
    (k l : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V l β z) k α y -
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V k β z) l α y =
    ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.riemann α ν ρ σ (ls.emb y) * V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
  have hxy : ls.emb y ∈ ls.ambient.domain := ls.emb_maps hy
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hemb_d : DifferentiableAt ℝ ls.emb y := ls.differentiableAt_emb hy le_rfl hemb1
  have hΓ_d : ∀ a b c, DifferentiableAt ℝ (ls.ambient.christoffel a b c) (ls.emb y) :=
    fun a b c => ls.ambient.differentiableAt_christoffel hxy hg a b c
  have hΓ_comp : ∀ a b c, DifferentiableAt ℝ (fun z => ls.ambient.christoffel a b c (ls.emb z)) y :=
    fun a b c => (hΓ_d a b c).comp y hemb_d
  have hV_d : ∀ β, DifferentiableAt ℝ (fun z => V z β) y :=
    fun β => differentiableAt_of_contDiffOn ls.isOpen_sliceDomain hy (by norm_num) (hV β)
  have hdV_d : ∀ p β, DifferentiableAt ℝ (partialDeriv p (fun z => V z β)) y :=
    fun p β => differentiableAt_partialDeriv p ls.isOpen_sliceDomain hy le_rfl (hV β)
  have ht_d : ∀ p μ, DifferentiableAt ℝ (ls.tangent p μ) y :=
    fun p μ => ls.differentiableAt_tangent hy le_rfl hemb p μ
  have hexpand : ∀ p q : Fin m,
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong V q β z) p α y =
        partialDeriv p (partialDeriv q (fun z => V z α)) y +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
            ls.tangent p ρ y) * ls.tangent q μ y * V y ν) +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv p (ls.tangent q μ) y * V y ν) +
        (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent q μ y *
            partialDeriv p (fun z => V z ν) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.ambient.christoffel σ μ ν (ls.emb y) *
            ls.tangent p ρ y * ls.tangent q μ y * V y ν) := by
    intro p q
    unfold ambientCovDerivAlong
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb z) * ls.tangent q μ z * V z ν) y :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)
    rw [partialDeriv_add p (hdV_d q α) hsum_d]
    rw [partialDeriv_sum Finset.univ p fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ => ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
    have hpd_inner : ∀ μ : Fin (m + 1),
        partialDeriv p (fun z => ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb z) * ls.tangent q μ z * V z ν) y =
          ∑ ν : Fin (m + 1),
            ((∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
                ls.tangent p ρ y) * ls.tangent q μ y * V y ν +
             ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv p (ls.tangent q μ) y * V y ν +
             ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent q μ y *
               partialDeriv p (fun z => V z ν) y) := by
      intro μ
      rw [partialDeriv_sum Finset.univ p fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv_mul p ((hΓ_comp α μ ν).fun_mul (ht_d q μ)) (hV_d ν),
          partialDeriv_mul p (hΓ_comp α μ ν) (ht_d q μ),
          partialDeriv_comp_emb p (hΓ_d α μ ν) hemb_d]
      simp_rw [tangent]
      ring
    simp_rw [hpd_inner, Finset.sum_add_distrib]
    have hsecond :
        ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            (partialDeriv q (fun z => V z σ) y +
              ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
                ls.ambient.christoffel σ μ ν (ls.emb y) * ls.tangent q μ y * V y ν) =
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α ρ σ (ls.emb y) * ls.ambient.christoffel σ μ ν (ls.emb y) *
            ls.tangent p ρ y * ls.tangent q μ y * V y ν) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) rfl ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsecond]
    abel
  rw [hexpand k l, hexpand l k]
  have hcomm_V : partialDeriv k (partialDeriv l (fun z => V z α)) y =
      partialDeriv l (partialDeriv k (fun z => V z α)) y :=
    partialDeriv_comm k l ls.isOpen_sliceDomain hy (hV α)
  have hcomm_e : ∀ μ : Fin (m + 1),
      partialDeriv k (ls.tangent l μ) y = partialDeriv l (ls.tangent k μ) y :=
    fun μ => partialDeriv_comm k l ls.isOpen_sliceDomain hy (hemb μ)
  have hcancel_e :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv k (ls.tangent l μ) y * V y ν =
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α μ ν (ls.emb y) * partialDeriv l (ls.tangent k μ) y * V y ν :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hcomm_e μ]
  rw [hcomm_V, hcancel_e]
  -- Now only the derivative-of-Γ and quadratic-Γ terms survive
  have hderiv1 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
          ls.tangent k ρ y) * ls.tangent l μ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv ρ (ls.ambient.christoffel α σ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_lhs =>
      arg 2; ext σ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hderiv2 :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
        (∑ ρ : Fin (m + 1), partialDeriv ρ (ls.ambient.christoffel α μ ν) (ls.emb y) *
          ls.tangent l ρ y) * ls.tangent k μ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv σ (ls.ambient.christoffel α ρ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_lhs =>
      arg 2; ext ρ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  have hquad1 :
      ∑ ρ : Fin (m + 1), ∑ lam : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
          ls.tangent k ρ y * ls.tangent l σ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ σ : Fin (m + 1), ∑ lam : Fin (m + 1),
      ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
        ls.tangent k ρ y * ls.tangent l σ y * V y ν)
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
        ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y) *
          ls.tangent k ρ y * ls.tangent l σ y * V y ν)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
  have hquad2 :
      ∑ σ : Fin (m + 1), ∑ lam : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1),
        ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
          ls.tangent l σ y * ls.tangent k ρ y * V y ν =
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ σ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ lam : Fin (m + 1),
      ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
        ls.tangent l σ y * ls.tangent k ρ y * V y ν)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ ρ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ lam : Fin (m + 1),
        ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y) *
          ls.tangent l σ y * ls.tangent k ρ y * V y ν)
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun lam _ => by ring
  have hriem :
      ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemann α ν ρ σ (ls.emb y) * V y ν * ls.tangent k ρ y * ls.tangent l σ y =
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv ρ (ls.ambient.christoffel α σ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) -
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        partialDeriv σ (ls.ambient.christoffel α ρ ν) (ls.emb y) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) +
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α ρ lam (ls.emb y) * ls.ambient.christoffel lam σ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) -
      (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        (∑ lam : Fin (m + 1),
          ls.ambient.christoffel α σ lam (ls.emb y) * ls.ambient.christoffel lam ρ ν (ls.emb y)) *
          V y ν * ls.tangent k ρ y * ls.tangent l σ y) := by
    unfold MetricField.riemann
    simp_rw [sub_mul, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hriem, ← hderiv1, ← hderiv2, ← hquad1, ← hquad2]
  ring

/-- Expansion of `D_k (D_l e_j) - D_l (D_k e_j)` in the adapted frame `{e_q, n}`:
`(D_k (D_l e_j) - D_l (D_k e_j))^α =
  ∑ q, (\hat{R}^q_{jkl} + s (K^q_l K_{jk} - K^q_k K_{jl})) e_q^α
  + s (\hat{\nabla}_l K_{jk} - \hat{\nabla}_k K_{jl}) n^α`. -/
theorem ambientCovDerivAlong_tangent_comm_frame {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (j k l : Fin m) (α : Fin (m + 1)) :
    ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) l β z) k α y -
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) k β z) l α y =
    (∑ q : Fin m,
      (ls.inducedMetric.riemann q j k l y +
        s * (ls.extCurvMixed q l y * ls.extCurv j k y -
             ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y) +
    s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
         ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
      ls.normal (ls.emb y) α := by
  have hg1 : ls.ambient.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have hemb1 : ls.IsSmoothEmb 1 := hemb.of_le (by norm_num)
  have hn1 : ls.IsSmoothNormal 1 := hn.of_le (by norm_num)
  have hh2 : ls.inducedMetric.IsSmooth 2 := ls.inducedMetric_isSmooth hg (by
    have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
    exact h21 ▸ hemb)
  have hΓh_d : ∀ p a b, DifferentiableAt ℝ (ls.inducedMetric.christoffel p a b) y :=
    fun p a b => ls.inducedMetric.differentiableAt_christoffel hy hh2 p a b
  have ht_d : ∀ p β, DifferentiableAt ℝ (ls.tangent p β) y :=
    fun p β => ls.differentiableAt_tangent hy (by norm_num) hemb p β
  have hK_d : ∀ a b, DifferentiableAt ℝ (ls.extCurv a b) y :=
    fun a b => ls.differentiableAt_extCurv hy hg hemb2 hn a b
  have hn_comp : ∀ β, DifferentiableAt ℝ (fun z => ls.normal (ls.emb z) β) y :=
    fun β => (ls.differentiableAt_normal hy le_rfl hn1 β).comp y
      (ls.differentiableAt_emb hy le_rfl hemb1)
  have hstep : ∀ p q : Fin m,
      ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q β z) p α y =
        (∑ r : Fin m,
          (partialDeriv p (ls.inducedMetric.christoffel r q j) y +
            (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
              ls.inducedMetric.christoffel t q j y) -
            s * ls.extCurv q j y * ls.extCurvMixed r p y) * ls.tangent r α y) -
        s * (partialDeriv p (ls.extCurv q j) y +
          ∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
          ls.normal (ls.emb y) α := by
    intro p q
    rw [ambientCovDerivAlong]
    rw [partialDeriv_congr_on p ls.isOpen_sliceDomain hy
        (fun z hz => ls.gauss_formula hz hg1 hemb2 hn1 q j α)]
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ t : Fin m,
        ls.inducedMetric.christoffel t q j z * ls.tangent t α z) y :=
      DifferentiableAt.fun_sum fun t _ => (hΓh_d t q j).fun_mul (ht_d t α)
    have hnorm_d : DifferentiableAt ℝ (fun z => s * ls.extCurv q j z * ls.normal (ls.emb z) α) y :=
      ((differentiableAt_const s).fun_mul (hK_d q j)).fun_mul (hn_comp α)
    rw [partialDeriv_sub p hsum_d hnorm_d,
        partialDeriv_sum Finset.univ p fun t _ => (hΓh_d t q j).fun_mul (ht_d t α),
        partialDeriv_mul p ((differentiableAt_const s).fun_mul (hK_d q j)) (hn_comp α),
        partialDeriv_const_mul p s (hK_d q j)]
    have hpd_tan : ∀ t : Fin m,
        partialDeriv p (fun z => ls.inducedMetric.christoffel t q j z * ls.tangent t α z) y =
          partialDeriv p (ls.inducedMetric.christoffel t q j) y * ls.tangent t α y +
            ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y :=
      fun t => partialDeriv_mul p (hΓh_d t q j) (ht_d t α)
    simp_rw [hpd_tan, Finset.sum_add_distrib]
    have hconn :
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y *
            ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q ν y =
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y)) -
        s * ls.extCurv q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.normal (ls.emb y) ν) := by
      have hsub : ∀ ν : Fin (m + 1),
          ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) q ν y =
          (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.tangent t ν y) -
            s * ls.extCurv q j y * ls.normal (ls.emb y) ν :=
        fun ν => ls.gauss_formula hy hg1 hemb2 hn1 q j ν
      simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        trans (∑ μ : Fin (m + 1), ∑ t : Fin m, ∑ ν : Fin (m + 1),
          ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y *
            (ls.inducedMetric.christoffel t q j y * ls.tangent t ν y))
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hconn]
    -- Combine `∂_p e_t^α + Γ^α_{μν} e_p^μ e_t^ν = (D_p e_t)^α` and apply Gauss formula
    have hcomb_tan :
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y) +
        (∑ t : Fin m, ls.inducedMetric.christoffel t q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y)) =
        (∑ r : Fin m,
          (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
            ls.inducedMetric.christoffel t q j y) * ls.tangent r α y) -
        s * (∑ t : Fin m, ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
          ls.normal (ls.emb y) α := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ t : Fin m,
          ls.inducedMetric.christoffel t q j y * partialDeriv p (ls.tangent t α) y +
          ls.inducedMetric.christoffel t q j y *
            (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
              ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.tangent t ν y) =
          (∑ r : Fin m, ls.inducedMetric.christoffel r p t y *
            ls.inducedMetric.christoffel t q j y * ls.tangent r α y) -
          s * (ls.inducedMetric.christoffel t q j y * ls.extCurv p t y) *
            ls.normal (ls.emb y) α := by
        intro t
        have hg_pt := ls.gauss_formula hy hg1 hemb2 hn1 p t α
        unfold ambientCovDerivAlong at hg_pt
        rw [← mul_add, hg_pt, mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
      · rw [Finset.mul_sum, Finset.sum_mul]
    -- Combine `∂_p (n^α ∘ emb) + Γ^α_{μν} e_p^μ n^ν = (D_p (n ∘ emb))^α` and apply Weingarten formula
    have hcomb_norm :
        s * ls.extCurv q j y * partialDeriv p (fun z => ls.normal (ls.emb z) α) y +
        s * ls.extCurv q j y *
          (∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            ls.ambient.christoffel α μ ν (ls.emb y) * ls.tangent p μ y * ls.normal (ls.emb y) ν) =
        ∑ r : Fin m, s * ls.extCurv q j y * ls.extCurvMixed r p y * ls.tangent r α y := by
      have hw := ls.weingarten_formula hy hg1 hemb2 hn1 p α
      rw [← ls.ambientCovDerivAlong_normal hy hemb1 hn1 p α] at hw
      unfold ambientCovDerivAlong at hw
      rw [← mul_add, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hrhs_split :
        ∑ r : Fin m,
          (partialDeriv p (ls.inducedMetric.christoffel r q j) y +
            (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
              ls.inducedMetric.christoffel t q j y) -
            s * ls.extCurv q j y * ls.extCurvMixed r p y) * ls.tangent r α y =
        (∑ r : Fin m, partialDeriv p (ls.inducedMetric.christoffel r q j) y * ls.tangent r α y) +
        (∑ r : Fin m, (∑ t : Fin m, ls.inducedMetric.christoffel r p t y *
          ls.inducedMetric.christoffel t q j y) * ls.tangent r α y) -
        (∑ r : Fin m, s * ls.extCurv q j y * ls.extCurvMixed r p y * ls.tangent r α y) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrhs_split, ← hcomb_norm]
    linarith [hcomb_tan]
  rw [hstep k l, hstep l k]
  have htan_eq :
      (∑ r : Fin m,
        (partialDeriv k (ls.inducedMetric.christoffel r l j) y +
          (∑ t : Fin m, ls.inducedMetric.christoffel r k t y *
            ls.inducedMetric.christoffel t l j y) -
          s * ls.extCurv l j y * ls.extCurvMixed r k y) * ls.tangent r α y) -
      (∑ r : Fin m,
        (partialDeriv l (ls.inducedMetric.christoffel r k j) y +
          (∑ t : Fin m, ls.inducedMetric.christoffel r l t y *
            ls.inducedMetric.christoffel t k j y) -
          s * ls.extCurv k j y * ls.extCurvMixed r l y) * ls.tangent r α y) =
      ∑ q : Fin m,
        (ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold MetricField.riemann
    rw [ls.extCurv_symm hy hg1 hemb2 hn1 l j, ls.extCurv_symm hy hg1 hemb2 hn1 k j]
    ring
  have hnorm_eq :
      -(s * (partialDeriv k (ls.extCurv l j) y +
        ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv k t y) *
        ls.normal (ls.emb y) α) +
      s * (partialDeriv l (ls.extCurv k j) y +
        ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv l t y) *
        ls.normal (ls.emb y) α =
      s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
           ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
        ls.normal (ls.emb y) α := by
    unfold MetricField.covDerivTensor02
    have hpd1 : partialDeriv k (ls.extCurv l j) y = partialDeriv k (fun z => ls.extCurv j l z) y :=
      partialDeriv_congr_on k ls.isOpen_sliceDomain hy
        (fun z hz => ls.extCurv_symm hz hg1 hemb2 hn1 l j)
    have hpd2 : partialDeriv l (ls.extCurv k j) y = partialDeriv l (fun z => ls.extCurv j k z) y :=
      partialDeriv_congr_on l ls.isOpen_sliceDomain hy
        (fun z hz => ls.extCurv_symm hz hg1 hemb2 hn1 k j)
    have hs1 : ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv k t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t l j y * ls.extCurv t k y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.extCurv_symm hy hg1 hemb2 hn1 k t]
    have hs2 : ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv l t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t k j y * ls.extCurv t l y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.extCurv_symm hy hg1 hemb2 hn1 l t]
    have hcancel :
        ∑ t : Fin m, ls.inducedMetric.christoffel t l k y * ls.extCurv j t y =
        ∑ t : Fin m, ls.inducedMetric.christoffel t k l y * ls.extCurv j t y :=
      Finset.sum_congr rfl fun t _ => by rw [ls.inducedMetric.christoffel_symm hy t l k]
    rw [hpd1, hpd2, hs1, hs2, hcancel]
    ring
  linarith [htan_eq, hnorm_eq]

/-- Helper: contracting `h_{iq} K^q_p` recovers `K_{ip}`. -/
theorem sum_h_mul_extCurvMixed {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain) (i p : Fin m) :
    ∑ q : Fin m, ls.inducedMetric.val y i q * ls.extCurvMixed q p y = ls.extCurv i p y := by
  unfold extCurvMixed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ l : Fin m, ∑ q : Fin m,
        ls.inducedMetric.val y i q * (ls.inducedMetric.inv y q l * ls.extCurv l p y)
      = ∑ l : Fin m,
          (∑ q : Fin m, ls.inducedMetric.val y i q * ls.inducedMetric.inv y q l) *
            ls.extCurv l p y := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ l : Fin m, (if i = l then (1 : ℝ) else 0) * ls.extCurv l p y := by
        refine Finset.sum_congr rfl fun l _ => by rw [ls.inducedMetric.sum_mul_inv hy i l]
    _ = ls.extCurv i p y := by simp

/-- **General Gauss equation** (arbitrary hypersurface, no Gaussian normal coordinates):
`∑ μ ν ρ σ, R_{μνρσ} e_i^μ e_j^ν e_k^ρ e_l^σ = \hat{R}_{ijkl} + s (K_{il} K_{jk} - K_{ik} K_{jl})`. -/
theorem gauss_equation {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (i j k l : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y =
      ls.inducedMetric.riemannLower i j k l y +
        s * (ls.extCurv i l y * ls.extCurv j k y -
             ls.extCurv i k y * ls.extCurv j l y) := by
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have htan2 : ∀ α, ContDiffOn ℝ 2 (ls.tangent j α) ls.sliceDomain :=
    fun α => ls.contDiffOn_tangent (k := 2) (by
      have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
      exact h21 ▸ hemb) j α
  -- Express LHS as `∑ μ α, g_{μα} e_i^μ (D_k (D_l e_j) - D_l (D_k e_j))^α`
  have hlhs :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y =
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) l β z) k α y -
           ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent j γ w) k β z) l α y) := by
    simp_rw [ls.ambientCovDerivAlong_comm hy hg hemb2 htan2 k l]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold MetricField.riemannLower
    conv_lhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    conv_rhs =>
      arg 2; ext α; rw [Finset.mul_sum]
      arg 2; ext ν; rw [Finset.mul_sum]
      arg 2; ext ρ; rw [Finset.mul_sum]
    trans (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
        ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    · trans (∑ ν : Fin (m + 1), ∑ α : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
          ls.tangent i μ y * ls.tangent j ν y * ls.tangent k ρ y * ls.tangent l σ y)
      · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hlhs]
  simp_rw [ls.ambientCovDerivAlong_tangent_comm_frame hy hg hemb hn j k l]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Normal part vanishes by `normal_orth`
  have hnorm_zero :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
                ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
            ls.normal (ls.emb y) α) = 0 := by
    have hfac :
        ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
          ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
            (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
                  ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y) *
              ls.normal (ls.emb y) α) =
        (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) l j k y -
              ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k j l y)) *
          (∑ α : Fin (m + 1), ∑ μ : Fin (m + 1),
            ls.ambient.val (ls.emb y) α μ * ls.normal (ls.emb y) α * ls.tangent i μ y) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [ls.ambient.symm_apply (ls.emb_maps hy) μ α]
      ring
    rw [hfac, ls.normal_orth_tangent hy i, mul_zero]
  rw [hnorm_zero, add_zero]
  -- Tangential part contracts `g_{μα} e_i^μ e_q^α = h_{iq}`
  have htan :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
          (∑ q : Fin m,
            (ls.inducedMetric.riemann q j k l y +
              s * (ls.extCurvMixed q l y * ls.extCurv j k y -
                   ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y) =
      ∑ q : Fin m,
        ls.inducedMetric.val y i q *
          (ls.inducedMetric.riemann q j k l y +
            s * (ls.extCurvMixed q l y * ls.extCurv j k y -
                 ls.extCurvMixed q k y * ls.extCurv j l y)) := by
    simp_rw [Finset.mul_sum]
    trans (∑ μ : Fin (m + 1), ∑ q : Fin m, ∑ α : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y *
        ((ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) * ls.tangent q α y))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change _ = (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.tangent i μ y * ls.tangent q α y) * _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
  rw [htan]
  unfold MetricField.riemannLower
  have hsplit : ∀ q : Fin m,
      ls.inducedMetric.val y i q *
        (ls.inducedMetric.riemann q j k l y +
          s * (ls.extCurvMixed q l y * ls.extCurv j k y -
               ls.extCurvMixed q k y * ls.extCurv j l y)) =
      ls.inducedMetric.val y i q * ls.inducedMetric.riemann q j k l y +
        s * ((ls.inducedMetric.val y i q * ls.extCurvMixed q l y) * ls.extCurv j k y -
             (ls.inducedMetric.val y i q * ls.extCurvMixed q k y) * ls.extCurv j l y) :=
    fun q => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ls.sum_h_mul_extCurvMixed hy i l, ls.sum_h_mul_extCurvMixed hy i k]

/-- **General Codazzi equation** (arbitrary hypersurface, no Gaussian normal coordinates):
`∑ μ ν ρ σ, R_{μνρσ} n^μ e_i^ν e_j^ρ e_k^σ = \hat{\nabla}_k K_{ij} - \hat{\nabla}_j K_{ik}`. -/
theorem codazzi_equation {y : Fin m → ℝ} (hy : y ∈ ls.sliceDomain)
    (hg : ls.ambient.IsSmooth 2) (hemb : ls.IsSmoothEmb 3) (hn : ls.IsSmoothNormal 2)
    (i j k : Fin m) :
    ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y =
      ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
        ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y := by
  have hemb2 : ls.IsSmoothEmb 2 := hemb.of_le (by norm_num)
  have htan2 : ∀ α, ContDiffOn ℝ 2 (ls.tangent i α) ls.sliceDomain :=
    fun α => ls.contDiffOn_tangent (k := 2) (by
      have h21 : (2 + 1 : WithTop ℕ∞) = 3 := by norm_num
      exact h21 ▸ hemb) i α
  -- Express LHS as `∑ μ α, g_{μα} n^μ (D_j (D_k e_i) - D_k (D_j e_i))^α`
  have hlhs :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.riemannLower μ ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y =
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent i γ w) k β z) j α y -
           ls.ambientCovDerivAlong (fun z β => ls.ambientCovDerivAlong (fun w γ => ls.tangent i γ w) j β z) k α y) := by
    simp_rw [ls.ambientCovDerivAlong_comm hy hg hemb2 htan2 j k]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold MetricField.riemannLower
    conv_lhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    conv_rhs =>
      arg 2; ext α; rw [Finset.mul_sum]
      arg 2; ext ν; rw [Finset.mul_sum]
      arg 2; ext ρ; rw [Finset.mul_sum]
    trans (∑ ν : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ α : Fin (m + 1), ∑ σ : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
        ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y)
    · refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    · trans (∑ ν : Fin (m + 1), ∑ α : Fin (m + 1), ∑ ρ : Fin (m + 1), ∑ σ : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.ambient.riemann α ν ρ σ (ls.emb y) *
          ls.normal (ls.emb y) μ * ls.tangent i ν y * ls.tangent j ρ y * ls.tangent k σ y)
      · refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hlhs]
  simp_rw [ls.ambientCovDerivAlong_tangent_comm_frame hy hg hemb hn i j k]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Tangential part vanishes by `normal_orth`
  have htan_zero :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (∑ q : Fin m,
            (ls.inducedMetric.riemann q i j k y +
              s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                   ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y) = 0 := by
    simp_rw [Finset.mul_sum]
    trans (∑ μ : Fin (m + 1), ∑ q : Fin m, ∑ α : Fin (m + 1),
      ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
        ((ls.inducedMetric.riemann q i j k y +
          s * (ls.extCurvMixed q k y * ls.extCurv i j y -
               ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hfac :
          ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
            ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
              ((ls.inducedMetric.riemann q i j k y +
                s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                     ls.extCurvMixed q j y * ls.extCurv i k y)) * ls.tangent q α y) =
          (ls.inducedMetric.riemann q i j k y +
            s * (ls.extCurvMixed q k y * ls.extCurv i j y -
                 ls.extCurvMixed q j y * ls.extCurv i k y)) *
            (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
              ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ * ls.tangent q α y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hfac, ls.normal_orth_tangent hy q, mul_zero]
  rw [htan_zero, zero_add]
  -- Normal part contracts `g_{μα} n^μ n^α = s`, and `s * s = 1`
  have hnorm :
      ∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
        ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ *
          (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
                ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y) *
            ls.normal (ls.emb y) α) =
      (s * (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
            ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y)) *
        (∑ μ : Fin (m + 1), ∑ α : Fin (m + 1),
          ls.ambient.val (ls.emb y) μ α * ls.normal (ls.emb y) μ * ls.normal (ls.emb y) α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hnorm, ls.normal_unit y hy]
  have hss := ls.s_mul_s
  linear_combination
    (ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) k i j y -
     ls.inducedMetric.covDerivTensor02 (fun z a b => ls.extCurv a b z) j i k y) * hss

end GaussCodazzi

end LevelSetHypersurface

end PseudoRiemannian
