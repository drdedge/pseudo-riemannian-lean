import PseudoRiemannian.Hypersurface.LevelSet.Basic

/-!
# Pullback connection along arbitrary variation maps

These are the pullback metric, torsion and curvature computations of the
level-set Gauss–Weingarten and Gauss–Codazzi modules, generalized to
independent source and target dimensions. A variation may have rank drop
and even constant endpoint edges. Its induced metric need not be invertible.
-/

namespace PseudoRiemannian.Penrose

open scoped ContDiff Matrix

/-- Parametrization into a metric chart, with no immersion hypothesis. -/
structure Variation (m n : ℕ) where
  ambient : MetricField n
  domain : Set (Fin m → ℝ)
  isOpen_domain : IsOpen domain
  point : (Fin m → ℝ) → Fin n → ℝ
  maps : Set.MapsTo point domain ambient.domain

namespace Variation

variable {m n : ℕ} (F : Variation m n)

noncomputable def tangent (i : Fin m) (μ : Fin n) (y : Fin m → ℝ) : ℝ :=
  partialDeriv i (fun z => F.point z μ) y

noncomputable def along (V : (Fin m → ℝ) → Fin n → ℝ)
    (i : Fin m) (α : Fin n) (y : Fin m → ℝ) : ℝ :=
  partialDeriv i (fun z => V z α) y +
    ∑ μ : Fin n, ∑ ν : Fin n,
      F.ambient.christoffel α μ ν (F.point y) * F.tangent i μ y * V y ν

def Regular (k : WithTop ℕ∞) : Prop :=
  ∀ μ : Fin n, ContDiffOn ℝ k (fun y => F.point y μ) F.domain

theorem Regular.of_le {F : Variation m n} {k l : WithTop ℕ∞}
    (h : F.Regular k) (hle : l ≤ k) :
    F.Regular l :=
  fun μ => (h μ).of_le hle

theorem contDiffOn_point {k : WithTop ℕ∞} (hemb : F.Regular k) :
    ContDiffOn ℝ k F.point F.domain :=
  contDiffOn_pi.mpr hemb

theorem differentiableAt_point {k : WithTop ℕ∞} {y : Fin m → ℝ} (hy : y ∈ F.domain)
    (hk : 1 ≤ k) (hemb : F.Regular k) :
    DifferentiableAt ℝ F.point y :=
  differentiableAt_of_contDiffOn F.isOpen_domain hy hk (F.contDiffOn_point hemb)

theorem differentiableAt_tangent {k : WithTop ℕ∞} {y : Fin m → ℝ} (hy : y ∈ F.domain)
    (hk : 2 ≤ k) (hemb : F.Regular k) (i : Fin m) (μ : Fin n) :
    DifferentiableAt ℝ (F.tangent i μ) y :=
  differentiableAt_partialDeriv i F.isOpen_domain hy hk (hemb μ)

/-- Metric compatibility along the variation. -/
theorem metric_compatibility {y : Fin m → ℝ} (hy : y ∈ F.domain)
    (hg : F.ambient.IsSmooth 1) (hemb : F.Regular 1)
    {U V : (Fin m → ℝ) → Fin n → ℝ}
    (hU : ∀ α, DifferentiableAt ℝ (fun z => U z α) y)
    (hV : ∀ β, DifferentiableAt ℝ (fun z => V z β) y)
    (i : Fin m) :
    partialDeriv i (fun z => ∑ α : Fin n, ∑ β : Fin n,
        F.ambient.val (F.point z) α β * U z α * V z β) y =
      (∑ α : Fin n, ∑ β : Fin n,
        F.ambient.val (F.point y) α β * F.along U i α y * V y β) +
      (∑ α : Fin n, ∑ β : Fin n,
        F.ambient.val (F.point y) α β * U y α * F.along V i β y) := by
  have hxy : F.point y ∈ F.ambient.domain := F.maps hy
  have hemb_d : DifferentiableAt ℝ F.point y := F.differentiableAt_point hy le_rfl hemb
  have hg_comp : ∀ α β, DifferentiableAt ℝ (fun z => F.ambient.val (F.point z) α β) y :=
    fun α β => (F.ambient.differentiableAt_val hxy le_rfl hg α β).comp y hemb_d
  rw [partialDeriv_sum Finset.univ i fun α _ =>
    DifferentiableAt.fun_sum fun β _ => ((hg_comp α β).fun_mul (hU α)).fun_mul (hV β)]
  have hterm : ∀ α : Fin n,
      partialDeriv i (fun z => ∑ β : Fin n,
          F.ambient.val (F.point z) α β * U z α * V z β) y =
        ∑ β : Fin n,
          (partialDeriv i (fun z => F.ambient.val (F.point z) α β) y * U y α * V y β +
           F.ambient.val (F.point y) α β * partialDeriv i (fun z => U z α) y * V y β +
           F.ambient.val (F.point y) α β * U y α * partialDeriv i (fun z => V z β) y) := by
    intro α
    rw [partialDeriv_sum Finset.univ i fun β _ => ((hg_comp α β).fun_mul (hU α)).fun_mul (hV β)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [partialDeriv_mul i ((hg_comp α β).fun_mul (hU α)) (hV β),
        partialDeriv_mul i (hg_comp α β) (hU α)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdg :
      ∑ α : Fin n, ∑ β : Fin n,
        partialDeriv i (fun z => F.ambient.val (F.point z) α β) y * U y α * V y β =
      (∑ α : Fin n, ∑ β : Fin n,
        F.ambient.val (F.point y) α β *
          (∑ μ : Fin n, ∑ ν : Fin n,
            F.ambient.christoffel α μ ν (F.point y) * F.tangent i μ y * U y ν) * V y β) +
      (∑ α : Fin n, ∑ β : Fin n,
        F.ambient.val (F.point y) α β * U y α *
          (∑ μ : Fin n, ∑ ν : Fin n,
            F.ambient.christoffel β μ ν (F.point y) * F.tangent i μ y * V y ν)) := by
    have h1 : ∀ α β : Fin n,
        partialDeriv i (fun z => F.ambient.val (F.point z) α β) y * U y α * V y β =
        (∑ μ : Fin n, ∑ ρ : Fin n,
          F.ambient.christoffel ρ μ α (F.point y) * F.ambient.val (F.point y) ρ β *
            F.tangent i μ y * U y α * V y β) +
        (∑ μ : Fin n, ∑ ρ : Fin n,
          F.ambient.christoffel ρ μ β (F.point y) * F.ambient.val (F.point y) α ρ *
            F.tangent i μ y * U y α * V y β) := by
      intro α β
      rw [LevelSetHypersurface.partialDeriv_comp_emb i (F.ambient.differentiableAt_val hxy le_rfl hg α β) hemb_d]
      have hmc : ∀ μ,
          partialDeriv μ (fun x => F.ambient.val x α β) (F.point y) =
            (∑ ρ : Fin n, F.ambient.christoffel ρ μ α (F.point y) * F.ambient.val (F.point y) ρ β) +
            (∑ ρ : Fin n, F.ambient.christoffel ρ μ β (F.point y) * F.ambient.val (F.point y) α ρ) :=
        fun μ => F.ambient.partialDeriv_val_eq_christoffel hxy μ α β
      simp_rw [hmc, add_mul, Finset.sum_add_distrib]
      rw [add_mul, add_mul]
      congr 1 <;> (
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        rfl)
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · -- First term: swap α ↔ ρ
      conv_rhs =>
        arg 2; ext α; arg 2; ext β
        rw [Finset.mul_sum, Finset.sum_mul]
        arg 2; ext μ; rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      trans (∑ μ : Fin n, ∑ α : Fin n, ∑ ρ : Fin n,
        F.ambient.christoffel ρ μ α (F.point y) * F.ambient.val (F.point y) ρ β *
          F.tangent i μ y * U y α * V y β)
      · rw [Finset.sum_comm]
      · trans (∑ μ : Fin n, ∑ ρ : Fin n, ∑ α : Fin n,
          F.ambient.christoffel ρ μ α (F.point y) * F.ambient.val (F.point y) ρ β *
            F.tangent i μ y * U y α * V y β)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun α _ => by ring
    · -- Second term: swap β ↔ ρ
      refine Finset.sum_congr rfl fun α _ => ?_
      conv_rhs =>
        arg 2; ext β
        rw [Finset.mul_sum]
        arg 2; ext μ; rw [Finset.mul_sum]
      trans (∑ μ : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
        F.ambient.christoffel ρ μ β (F.point y) * F.ambient.val (F.point y) α ρ *
          F.tangent i μ y * U y α * V y β)
      · rw [Finset.sum_comm]
      · trans (∑ μ : Fin n, ∑ ρ : Fin n, ∑ β : Fin n,
          F.ambient.christoffel ρ μ β (F.point y) * F.ambient.val (F.point y) α ρ *
            F.tangent i μ y * U y α * V y β)
        · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun β _ => by ring
  rw [hdg]
  unfold along
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Vanishing torsion along the variation. -/
theorem torsion {y : Fin m → ℝ} (hy : y ∈ F.domain)
    (hemb : F.Regular 2) (i j : Fin m) (α : Fin n) :
    F.along (fun z β => F.tangent j β z) i α y =
      F.along (fun z β => F.tangent i β z) j α y := by
  have hxy : F.point y ∈ F.ambient.domain := F.maps hy
  unfold along tangent
  rw [partialDeriv_comm i j F.isOpen_domain hy (hemb α)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [F.ambient.christoffel_symm hxy α ν μ]
  ring

/-- Commutator of two pullback derivatives along the variation. -/
theorem commutator {y : Fin m → ℝ} (hy : y ∈ F.domain)
    (hg : F.ambient.IsSmooth 2) (hemb : F.Regular 2)
    {V : (Fin m → ℝ) → Fin n → ℝ}
    (hV : ∀ α, ContDiffOn ℝ 2 (fun z => V z α) F.domain)
    (k l : Fin m) (α : Fin n) :
    F.along (fun z β => F.along V l β z) k α y -
      F.along (fun z β => F.along V k β z) l α y =
    ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
      F.ambient.riemann α ν ρ σ (F.point y) * V y ν * F.tangent k ρ y * F.tangent l σ y := by
  have hxy : F.point y ∈ F.ambient.domain := F.maps hy
  have hemb1 : F.Regular 1 := hemb.of_le (by norm_num)
  have hemb_d : DifferentiableAt ℝ F.point y := F.differentiableAt_point hy le_rfl hemb1
  have hΓ_d : ∀ a b c, DifferentiableAt ℝ (F.ambient.christoffel a b c) (F.point y) :=
    fun a b c => F.ambient.differentiableAt_christoffel hxy hg a b c
  have hΓ_comp : ∀ a b c, DifferentiableAt ℝ (fun z => F.ambient.christoffel a b c (F.point z)) y :=
    fun a b c => (hΓ_d a b c).comp y hemb_d
  have hV_d : ∀ β, DifferentiableAt ℝ (fun z => V z β) y :=
    fun β => differentiableAt_of_contDiffOn F.isOpen_domain hy (by norm_num) (hV β)
  have hdV_d : ∀ p β, DifferentiableAt ℝ (partialDeriv p (fun z => V z β)) y :=
    fun p β => differentiableAt_partialDeriv p F.isOpen_domain hy le_rfl (hV β)
  have ht_d : ∀ p μ, DifferentiableAt ℝ (F.tangent p μ) y :=
    fun p μ => F.differentiableAt_tangent hy le_rfl hemb p μ
  have hexpand : ∀ p q : Fin m,
      F.along (fun z β => F.along V q β z) p α y =
        partialDeriv p (partialDeriv q (fun z => V z α)) y +
        (∑ μ : Fin n, ∑ ν : Fin n,
          (∑ ρ : Fin n, partialDeriv ρ (F.ambient.christoffel α μ ν) (F.point y) *
            F.tangent p ρ y) * F.tangent q μ y * V y ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          F.ambient.christoffel α μ ν (F.point y) * partialDeriv p (F.tangent q μ) y * V y ν) +
        (∑ μ : Fin n, ∑ ν : Fin n,
          F.ambient.christoffel α μ ν (F.point y) * F.tangent q μ y *
            partialDeriv p (fun z => V z ν) y) +
        (∑ ρ : Fin n, ∑ σ : Fin n,
          F.ambient.christoffel α ρ σ (F.point y) * F.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin n, ∑ σ : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          F.ambient.christoffel α ρ σ (F.point y) * F.ambient.christoffel σ μ ν (F.point y) *
            F.tangent p ρ y * F.tangent q μ y * V y ν) := by
    intro p q
    unfold along
    have hsum_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin n, ∑ ν : Fin n,
        F.ambient.christoffel α μ ν (F.point z) * F.tangent q μ z * V z ν) y :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)
    rw [partialDeriv_add p (hdV_d q α) hsum_d]
    rw [partialDeriv_sum Finset.univ p fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ => ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
    have hpd_inner : ∀ μ : Fin n,
        partialDeriv p (fun z => ∑ ν : Fin n,
            F.ambient.christoffel α μ ν (F.point z) * F.tangent q μ z * V z ν) y =
          ∑ ν : Fin n,
            ((∑ ρ : Fin n, partialDeriv ρ (F.ambient.christoffel α μ ν) (F.point y) *
                F.tangent p ρ y) * F.tangent q μ y * V y ν +
             F.ambient.christoffel α μ ν (F.point y) * partialDeriv p (F.tangent q μ) y * V y ν +
             F.ambient.christoffel α μ ν (F.point y) * F.tangent q μ y *
               partialDeriv p (fun z => V z ν) y) := by
      intro μ
      rw [partialDeriv_sum Finset.univ p fun ν _ =>
        ((hΓ_comp α μ ν).fun_mul (ht_d q μ)).fun_mul (hV_d ν)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [partialDeriv_mul p ((hΓ_comp α μ ν).fun_mul (ht_d q μ)) (hV_d ν),
          partialDeriv_mul p (hΓ_comp α μ ν) (ht_d q μ),
          LevelSetHypersurface.partialDeriv_comp_emb p (hΓ_d α μ ν) hemb_d]
      simp_rw [tangent]
      ring
    simp_rw [hpd_inner, Finset.sum_add_distrib]
    have hsecond :
        ∑ ρ : Fin n, ∑ σ : Fin n,
          F.ambient.christoffel α ρ σ (F.point y) * F.tangent p ρ y *
            (partialDeriv q (fun z => V z σ) y +
              ∑ μ : Fin n, ∑ ν : Fin n,
                F.ambient.christoffel σ μ ν (F.point y) * F.tangent q μ y * V y ν) =
        (∑ ρ : Fin n, ∑ σ : Fin n,
          F.ambient.christoffel α ρ σ (F.point y) * F.tangent p ρ y *
            partialDeriv q (fun z => V z σ) y) +
        (∑ ρ : Fin n, ∑ σ : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          F.ambient.christoffel α ρ σ (F.point y) * F.ambient.christoffel σ μ ν (F.point y) *
            F.tangent p ρ y * F.tangent q μ y * V y ν) := by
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
    partialDeriv_comm k l F.isOpen_domain hy (hV α)
  have hcomm_e : ∀ μ : Fin n,
      partialDeriv k (F.tangent l μ) y = partialDeriv l (F.tangent k μ) y :=
    fun μ => partialDeriv_comm k l F.isOpen_domain hy (hemb μ)
  have hcancel_e :
      ∑ μ : Fin n, ∑ ν : Fin n,
        F.ambient.christoffel α μ ν (F.point y) * partialDeriv k (F.tangent l μ) y * V y ν =
      ∑ μ : Fin n, ∑ ν : Fin n,
        F.ambient.christoffel α μ ν (F.point y) * partialDeriv l (F.tangent k μ) y * V y ν :=
    Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hcomm_e μ]
  rw [hcomm_V, hcancel_e]
  -- Now only the derivative-of-Γ and quadratic-Γ terms survive
  have hderiv1 :
      ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ ρ : Fin n, partialDeriv ρ (F.ambient.christoffel α μ ν) (F.point y) *
          F.tangent k ρ y) * F.tangent l μ y * V y ν =
      ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        partialDeriv ρ (F.ambient.christoffel α σ ν) (F.point y) *
          V y ν * F.tangent k ρ y * F.tangent l σ y := by
    conv_lhs =>
      arg 2; ext σ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hderiv2 :
      ∑ μ : Fin n, ∑ ν : Fin n,
        (∑ ρ : Fin n, partialDeriv ρ (F.ambient.christoffel α μ ν) (F.point y) *
          F.tangent l ρ y) * F.tangent k μ y * V y ν =
      ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        partialDeriv σ (F.ambient.christoffel α ρ ν) (F.point y) *
          V y ν * F.tangent k ρ y * F.tangent l σ y := by
    conv_lhs =>
      arg 2; ext ρ; arg 2; ext ν; rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun σ _ => by ring
  have hquad1 :
      ∑ ρ : Fin n, ∑ lam : Fin n, ∑ σ : Fin n, ∑ ν : Fin n,
        F.ambient.christoffel α ρ lam (F.point y) * F.ambient.christoffel lam σ ν (F.point y) *
          F.tangent k ρ y * F.tangent l σ y * V y ν =
      ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        (∑ lam : Fin n,
          F.ambient.christoffel α ρ lam (F.point y) * F.ambient.christoffel lam σ ν (F.point y)) *
          V y ν * F.tangent k ρ y * F.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ ρ : Fin n, ∑ ν : Fin n, ∑ σ : Fin n, ∑ lam : Fin n,
      F.ambient.christoffel α ρ lam (F.point y) * F.ambient.christoffel lam σ ν (F.point y) *
        F.tangent k ρ y * F.tangent l σ y * V y ν)
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ σ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n,
        F.ambient.christoffel α ρ lam (F.point y) * F.ambient.christoffel lam σ ν (F.point y) *
          F.tangent k ρ y * F.tangent l σ y * V y ν)
      · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ =>
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
  have hquad2 :
      ∑ σ : Fin n, ∑ lam : Fin n, ∑ ρ : Fin n, ∑ ν : Fin n,
        F.ambient.christoffel α σ lam (F.point y) * F.ambient.christoffel lam ρ ν (F.point y) *
          F.tangent l σ y * F.tangent k ρ y * V y ν =
      ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        (∑ lam : Fin n,
          F.ambient.christoffel α σ lam (F.point y) * F.ambient.christoffel lam ρ ν (F.point y)) *
          V y ν * F.tangent k ρ y * F.tangent l σ y := by
    conv_rhs =>
      arg 2; ext ν; arg 2; ext ρ; arg 2; ext σ
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    trans (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
      F.ambient.christoffel α σ lam (F.point y) * F.ambient.christoffel lam ρ ν (F.point y) *
        F.tangent l σ y * F.tangent k ρ y * V y ν)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      trans (∑ ρ : Fin n, ∑ ν : Fin n, ∑ lam : Fin n,
        F.ambient.christoffel α σ lam (F.point y) * F.ambient.christoffel lam ρ ν (F.point y) *
          F.tangent l σ y * F.tangent k ρ y * V y ν)
      · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun lam _ => by ring
  have hriem :
      ∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        F.ambient.riemann α ν ρ σ (F.point y) * V y ν * F.tangent k ρ y * F.tangent l σ y =
      (∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        partialDeriv ρ (F.ambient.christoffel α σ ν) (F.point y) *
          V y ν * F.tangent k ρ y * F.tangent l σ y) -
      (∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        partialDeriv σ (F.ambient.christoffel α ρ ν) (F.point y) *
          V y ν * F.tangent k ρ y * F.tangent l σ y) +
      (∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        (∑ lam : Fin n,
          F.ambient.christoffel α ρ lam (F.point y) * F.ambient.christoffel lam σ ν (F.point y)) *
          V y ν * F.tangent k ρ y * F.tangent l σ y) -
      (∑ ν : Fin n, ∑ ρ : Fin n, ∑ σ : Fin n,
        (∑ lam : Fin n,
          F.ambient.christoffel α σ lam (F.point y) * F.ambient.christoffel lam ρ ν (F.point y)) *
          V y ν * F.tangent k ρ y * F.tangent l σ y) := by
    unfold MetricField.riemann
    simp_rw [sub_mul, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hriem, ← hderiv1, ← hderiv2, ← hquad1, ← hquad2]
  ring

end Variation
end PseudoRiemannian.Penrose
