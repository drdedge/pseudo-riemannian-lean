import PseudoRiemannian.Integral.VolumeDivergence

/-!
# Einstein–Hilbert decomposition, Dirac first-order Lagrangian, and Gibbons–Hawking–York term

This file establishes the classical Palatini / Dirac decomposition of the Einstein–Hilbert scalar
curvature density into a first-order (`ΓΓ`) bulk Lagrangian plus a total covariant divergence,
integrates it on coordinate boxes via the metric divergence theorem, and identifies the normal
boundary flux on Gaussian-normal slices with the Gibbons–Hawking–York extrinsic curvature term:

* `MetricField.diracLagrangian`:
  `L_Dirac = ∑_{α,β,ρ,λ} g^{αβ} (Γ^ρ_{αλ} Γ^λ_{βρ} - Γ^ρ_{αβ} Γ^λ_{ρλ})`.
* `MetricField.ehBoundaryVec`:
  `W^μ = ∑_{α,β} g^{αβ} Γ^μ_{αβ} - ∑_{α,β} g^{μα} Γ^β_{αβ}`.
* `MetricField.scalarCurvature_eq_diracLagrangian_add_div`:
  `R = L_Dirac + ∑_μ ∇_μ W^μ` (for `C^2` metrics).
* `MetricField.volDensity_mul_scalarCurvature_eq`:
  `√|det g| R = √|det g| L_Dirac + ∑_μ ∂_μ (√|det g| W^μ)`.
* `MetricField.integral_einsteinHilbert_box`:
  integrated Einstein–Hilbert + boundary flux identity on a coordinate box `Icc a b ⊆ g.domain`.
* `MetricField.extrinsicCurvatureTrace` and `MetricField.ehBoundaryVec_zero_of_gaussianNormal`:
  in Gaussian-normal coordinates (`g_{00} = s` with `s^2 = 1`, `g_{0, i+1} = 0`),
  `W^0 = -2 s K`, so adding the Gibbons–Hawking–York boundary term `2 s K` cancels the normal
  flux on `x^0 = const` faces (`ehBoundaryVec_zero_add_ghy_eq_zero`).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

namespace MetricField

section DiracDecomposition

variable {n : ℕ} (g : MetricField n)

/-- The Dirac (first-order `ΓΓ`) gravitational Lagrangian:
`L_Dirac(x) = ∑_{α,β,ρ,λ} g^{αβ} (Γ^ρ_{αλ} Γ^λ_{βρ} - Γ^ρ_{αβ} Γ^λ_{ρλ})`. -/
noncomputable def diracLagrangian (x : Fin n → ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
    g.inv x α β *
      (g.christoffel ρ α lam x * g.christoffel lam β ρ x -
       g.christoffel ρ α β x * g.christoffel lam ρ lam x)

/-- The Einstein–Hilbert boundary vector field:
`W^μ(x) = ∑_{α,β} g^{αβ} Γ^μ_{αβ} - ∑_{α,β} g^{μα} Γ^β_{αβ}`. -/
noncomputable def ehBoundaryVec (x : Fin n → ℝ) (μ : Fin n) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, g.inv x α β * g.christoffel μ α β x -
    ∑ α : Fin n, ∑ β : Fin n, g.inv x μ α * g.christoffel β α β x

/-- If `g` is `C^{k+1}` on `g.domain`, then `diracLagrangian` is `C^k` on `g.domain`. -/
theorem contDiffOn_diracLagrangian {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 1)) :
    ContDiffOn ℝ k g.diracLagrangian g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold diracLagrangian
  refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    ContDiffOn.sum fun ρ _ => ContDiffOn.sum fun lam _ => ?_
  refine (g.contDiffOn_inv hgk α β).mul ?_
  exact ((g.contDiffOn_christoffel hg ρ α lam).mul (g.contDiffOn_christoffel hg lam β ρ)).sub
    ((g.contDiffOn_christoffel hg ρ α β).mul (g.contDiffOn_christoffel hg lam ρ lam))

/-- If `g` is `C^{k+1}` on `g.domain`, then each component of `ehBoundaryVec` is `C^k`
on `g.domain`. -/
theorem contDiffOn_ehBoundaryVec {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 1)) (μ : Fin n) :
    ContDiffOn ℝ k (fun x => g.ehBoundaryVec x μ) g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold ehBoundaryVec
  refine (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (g.contDiffOn_inv hgk α β).mul (g.contDiffOn_christoffel hg μ α β)).sub ?_
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (g.contDiffOn_inv hgk μ α).mul (g.contDiffOn_christoffel hg β α β)

/-- If `g` is `C^{k+2}` on `g.domain`, then `scalarCurvature` is `C^k` on `g.domain`. -/
theorem contDiffOn_scalarCurvature {k : WithTop ℕ∞} (hg : g.IsSmooth (k + 2)) :
    ContDiffOn ℝ k g.scalarCurvature g.domain := by
  have hgk : g.IsSmooth k := fun a b => (hg a b).of_le le_self_add
  unfold scalarCurvature ricci
  refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun ν _ => ?_
  exact (g.contDiffOn_inv hgk σ ν).mul (ContDiffOn.sum fun ρ _ => g.contDiffOn_riemann hg ρ σ ρ ν)

/-- Helper: first partial-derivative sum `∑ μ, ∂_μ (∑ α β, g^{αβ} Γ^μ_{αβ})`. -/
private theorem sum_partialDeriv_ehBoundaryVec_part1 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) :
    (∑ μ : Fin n, partialDeriv μ (fun y =>
      ∑ α : Fin n, ∑ β : Fin n, g.inv y α β * g.christoffel μ α β y) x) =
    -2 * (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
        g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x)) +
      ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
        g.inv x α β * partialDeriv ρ (g.christoffel ρ α β) x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hdiff : ∀ μ : Fin n,
      partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, g.inv y α β * g.christoffel μ α β y) x =
      (∑ α : Fin n, ∑ β : Fin n,
        partialDeriv μ (fun y => g.inv y α β) x * g.christoffel μ α β x) +
      (∑ α : Fin n, ∑ β : Fin n,
        g.inv x α β * partialDeriv μ (g.christoffel μ α β) x) := by
    intro μ
    rw [partialDeriv_sum Finset.univ μ (fun α _ =>
      DifferentiableAt.fun_sum fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 α β).fun_mul
          (g.differentiableAt_christoffel hx hg μ α β))]
    have hinner : ∀ α : Fin n,
        partialDeriv μ (fun y => ∑ β : Fin n, g.inv y α β * g.christoffel μ α β y) x =
        (∑ β : Fin n, partialDeriv μ (fun y => g.inv y α β) x * g.christoffel μ α β x) +
        (∑ β : Fin n, g.inv x α β * partialDeriv μ (g.christoffel μ α β) x) := by
      intro α
      rw [partialDeriv_sum Finset.univ μ (fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 α β).fun_mul
          (g.differentiableAt_christoffel hx hg μ α β)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        partialDeriv_mul μ (g.differentiableAt_inv hx le_rfl hg1 α β)
          (g.differentiableAt_christoffel hx hg μ α β)
    simp_rw [hinner, Finset.sum_add_distrib]
  simp_rw [hdiff, Finset.sum_add_distrib]
  congr 1
  · have hexp : ∀ μ α β : Fin n,
        partialDeriv μ (fun y => g.inv y α β) x * g.christoffel μ α β x =
        -(∑ lam : Fin n, g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x) -
        (∑ lam : Fin n, g.christoffel β μ lam x * g.inv x α lam * g.christoffel μ α β x) := by
      intro μ α β
      rw [g.partialDeriv_inv_eq_christoffel hx hg1 μ α β]
      simp only [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hterm1 :
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x) := by
      calc
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x)
          = ∑ μ : Fin n, ∑ α : Fin n, ∑ lam : Fin n, ∑ β : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_comm
        _ = ∑ μ : Fin n, ∑ lam : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        _ = ∑ lam : Fin n, ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := Finset.sum_comm
        _ = ∑ lam : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ α : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
              Finset.sum_comm
        _ = ∑ lam : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ α : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_comm
        _ = ∑ lam : Fin n, ∑ β : Fin n, ∑ α : Fin n, ∑ μ : Fin n,
            g.christoffel α μ lam x * g.inv x lam β * g.christoffel μ α β x := by
            refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_comm
        _ = ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
            g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun lam _ => ?_
            rw [g.christoffel_symm hx ρ lam α, g.christoffel_symm hx lam ρ β]
            ring
    have hterm2 :
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.christoffel β μ lam x * g.inv x α lam * g.christoffel μ α β x) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x) := by
      rw [← hterm1]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun lam _ => ?_
      rw [g.inv_symm_apply hx β lam, g.christoffel_symm hx μ β α]
    rw [hterm1, hterm2]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]

/-- Helper: second partial-derivative sum `∑ μ, ∂_μ (∑ α β, g^{μα} Γ^β_{αβ})`. -/
private theorem sum_partialDeriv_ehBoundaryVec_part2 {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) :
    (∑ μ : Fin n, partialDeriv μ (fun y =>
      ∑ α : Fin n, ∑ β : Fin n, g.inv y μ α * g.christoffel β α β y) x) =
    -((∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
        g.inv x lam α * (g.christoffel μ μ lam x * g.christoffel β α β x)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
        g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x))) +
      ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
        g.inv x α β * partialDeriv β (g.christoffel ρ ρ α) x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hdiff : ∀ μ : Fin n,
      partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, g.inv y μ α * g.christoffel β α β y) x =
      (∑ α : Fin n, ∑ β : Fin n,
        partialDeriv μ (fun y => g.inv y μ α) x * g.christoffel β α β x) +
      (∑ α : Fin n, ∑ β : Fin n,
        g.inv x μ α * partialDeriv μ (g.christoffel β α β) x) := by
    intro μ
    rw [partialDeriv_sum Finset.univ μ (fun α _ =>
      DifferentiableAt.fun_sum fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 μ α).fun_mul
          (g.differentiableAt_christoffel hx hg β α β))]
    have hinner : ∀ α : Fin n,
        partialDeriv μ (fun y => ∑ β : Fin n, g.inv y μ α * g.christoffel β α β y) x =
        (∑ β : Fin n, partialDeriv μ (fun y => g.inv y μ α) x * g.christoffel β α β x) +
        (∑ β : Fin n, g.inv x μ α * partialDeriv μ (g.christoffel β α β) x) := by
      intro α
      rw [partialDeriv_sum Finset.univ μ (fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 μ α).fun_mul
          (g.differentiableAt_christoffel hx hg β α β)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ =>
        partialDeriv_mul μ (g.differentiableAt_inv hx le_rfl hg1 μ α)
          (g.differentiableAt_christoffel hx hg β α β)
    simp_rw [hinner, Finset.sum_add_distrib]
  simp_rw [hdiff, Finset.sum_add_distrib]
  congr 1
  · have hexp : ∀ μ α β : Fin n,
        partialDeriv μ (fun y => g.inv y μ α) x * g.christoffel β α β x =
        -(∑ lam : Fin n, g.christoffel μ μ lam x * g.inv x lam α * g.christoffel β α β x) -
        (∑ lam : Fin n, g.christoffel α μ lam x * g.inv x μ lam * g.christoffel β α β x) := by
      intro μ α β
      rw [g.partialDeriv_inv_eq_christoffel hx hg1 μ μ α]
      simp only [sub_mul, neg_mul, Finset.sum_mul]
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hterm1 :
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.christoffel μ μ lam x * g.inv x lam α * g.christoffel β α β x) =
        ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.inv x lam α * (g.christoffel μ μ lam x * g.christoffel β α β x) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun lam _ => by ring
    have hterm2 :
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.christoffel α μ lam x * g.inv x μ lam * g.christoffel β α β x) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x) := by
      calc
        (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
            g.christoffel α μ lam x * g.inv x μ lam * g.christoffel β α β x)
          = ∑ μ : Fin n, ∑ α : Fin n, ∑ lam : Fin n, ∑ β : Fin n,
            g.christoffel α μ lam x * g.inv x μ lam * g.christoffel β α β x := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_comm
        _ = ∑ μ : Fin n, ∑ lam : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            g.christoffel α μ lam x * g.inv x μ lam * g.christoffel β α β x := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        _ = ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
            g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun lam _ => by ring
    rw [hterm1, hterm2]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun β _ => ?_
    rw [g.inv_symm_apply hx μ α]
    have hsym : partialDeriv μ (g.christoffel β α β) x =
        partialDeriv μ (g.christoffel β β α) x :=
      partialDeriv_congr_on μ g.isOpen_domain hx (fun _ hy => g.christoffel_symm hy β α β)
    rw [hsym]

/-- Helper: connection contraction `∑ μ σ, Γ^μ_{μσ} W^σ`. -/
private theorem sum_christoffel_mul_ehBoundaryVec {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    (∑ μ : Fin n, ∑ σ : Fin n, g.christoffel μ μ σ x * g.ehBoundaryVec x σ) =
    (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
      g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x)) -
    (∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
      g.inv x lam α * (g.christoffel μ μ lam x * g.christoffel β α β x)) := by
  unfold ehBoundaryVec
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_
  · calc
      (∑ μ : Fin n, ∑ σ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x))
        = ∑ μ : Fin n, ∑ α : Fin n, ∑ σ : Fin n, ∑ β : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ μ : Fin n, ∑ σ : Fin n, ∑ β : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x) := Finset.sum_comm
      _ = ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ σ : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ σ : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ β : Fin n, ∑ σ : Fin n, ∑ μ : Fin n,
          g.christoffel μ μ σ x * (g.inv x α β * g.christoffel σ α β x) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun lam _ => ?_
          rw [g.christoffel_symm hx lam lam ρ]
          ring
  · calc
      (∑ μ : Fin n, ∑ σ : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          g.christoffel μ μ σ x * (g.inv x σ α * g.christoffel β α β x))
        = ∑ μ : Fin n, ∑ α : Fin n, ∑ σ : Fin n, ∑ β : Fin n,
          g.christoffel μ μ σ x * (g.inv x σ α * g.christoffel β α β x) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ σ : Fin n,
          g.christoffel μ μ σ x * (g.inv x σ α * g.christoffel β α β x) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ μ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ lam : Fin n,
          g.inv x lam α * (g.christoffel μ μ lam x * g.christoffel β α β x) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun lam _ => by ring

/-- Pointwise Einstein–Hilbert decomposition (for a `C^2` metric):
`R(x) = L_Dirac(x) + ∑ μ, ∇_μ W^μ(x)`. -/
theorem scalarCurvature_eq_diracLagrangian_add_div {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) :
    g.scalarCurvature x =
      g.diracLagrangian x + ∑ μ : Fin n, g.covDerivVector g.ehBoundaryVec μ μ x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have hL :
      g.diracLagrangian x =
      (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
        g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x)) -
      (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
        g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x)) := by
    unfold diracLagrangian
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hR :
      g.scalarCurvature x =
      ((∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
          g.inv x α β * partialDeriv ρ (g.christoffel ρ α β) x) -
       (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
          g.inv x α β * partialDeriv β (g.christoffel ρ ρ α) x)) +
      ((∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x)) -
       (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x))) := by
    unfold scalarCurvature ricci riemann
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hR1 :
        (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n,
          g.inv x σ ν * partialDeriv ρ (g.christoffel ρ ν σ) x) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
          g.inv x α β * partialDeriv ρ (g.christoffel ρ α β) x := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => ?_
      have hsym : partialDeriv ρ (g.christoffel ρ ν σ) x =
          partialDeriv ρ (g.christoffel ρ σ ν) x :=
        partialDeriv_congr_on ρ g.isOpen_domain hx (fun _ hy => g.christoffel_symm hy ρ ν σ)
      rw [hsym]
    have hR3 :
        (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x σ ν * (g.christoffel ρ ρ lam x * g.christoffel lam ν σ x)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x) := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [g.christoffel_symm hx ρ ν σ, g.christoffel_symm hx lam lam ρ]
      ring
    have hR4 :
        (∑ σ : Fin n, ∑ ν : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x σ ν * (g.christoffel ρ ν lam x * g.christoffel lam ρ σ x)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [g.inv_symm_apply hx β α, g.christoffel_symm hx lam ρ β]
    rw [hR1, hR3, hR4]
    ring
  have hpd_split :
      (∑ μ : Fin n, partialDeriv μ (fun y => g.ehBoundaryVec y μ) x) =
      (∑ μ : Fin n, partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, g.inv y α β * g.christoffel μ α β y) x) -
      (∑ μ : Fin n, partialDeriv μ (fun y =>
        ∑ α : Fin n, ∑ β : Fin n, g.inv y μ α * g.christoffel β α β y) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    unfold ehBoundaryVec
    exact partialDeriv_sub μ
      (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 α β).fun_mul
          (g.differentiableAt_christoffel hx hg μ α β))
      (DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        (g.differentiableAt_inv hx le_rfl hg1 μ α).fun_mul
          (g.differentiableAt_christoffel hx hg β α β))
  have hdiv :
      (∑ μ : Fin n, g.covDerivVector g.ehBoundaryVec μ μ x) =
      ((∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
          g.inv x α β * partialDeriv ρ (g.christoffel ρ α β) x) -
       (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n,
          g.inv x α β * partialDeriv β (g.christoffel ρ ρ α) x)) +
      (2 * (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α β x * g.christoffel lam ρ lam x)) -
       2 * (∑ α : Fin n, ∑ β : Fin n, ∑ ρ : Fin n, ∑ lam : Fin n,
          g.inv x α β * (g.christoffel ρ α lam x * g.christoffel lam β ρ x))) := by
    unfold covDerivVector
    rw [Finset.sum_add_distrib, hpd_split, g.sum_partialDeriv_ehBoundaryVec_part1 hx hg,
      g.sum_partialDeriv_ehBoundaryVec_part2 hx hg, g.sum_christoffel_mul_ehBoundaryVec hx]
    ring
  rw [hR, hL, hdiv]
  ring

/-- Density form of the Einstein–Hilbert decomposition (for a `C^2` metric):
`√|det g| R = √|det g| L_Dirac + ∑ μ, ∂_μ (√|det g| W^μ)`. -/
theorem volDensity_mul_scalarCurvature_eq {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2) :
    g.volDensity x * g.scalarCurvature x =
      g.volDensity x * g.diracLagrangian x +
        ∑ μ : Fin n, partialDeriv μ (fun y => g.volDensity y * g.ehBoundaryVec y μ) x := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hW_diff : ∀ μ : Fin n, DifferentiableAt ℝ (fun y => g.ehBoundaryVec y μ) x :=
    fun μ => differentiableAt_of_contDiffOn g.isOpen_domain hx le_rfl
      (g.contDiffOn_ehBoundaryVec (k := 1) (h11.symm ▸ hg) μ)
  rw [g.scalarCurvature_eq_diracLagrangian_add_div hx hg, mul_add,
    g.volDensity_mul_divVector hx hg1 hW_diff]

end DiracDecomposition

section BoxIntegration

variable {n : ℕ} (g : MetricField (n + 1))

/-- **Integrated Einstein–Hilbert + boundary flux identity on a coordinate box**:
for a `C^2` metric on `g.domain` and a box `Set.Icc a b ⊆ g.domain` (`a ≤ b`),
`∫_{Icc a b} √|det g| R = ∫_{Icc a b} √|det g| L_Dirac + (boundary flux of √|det g| W^i)`. -/
theorem integral_einsteinHilbert_box
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (hbox : Set.Icc a b ⊆ g.domain)
    (hg : g.IsSmooth 2) :
    (∫ x in Set.Icc a b, g.volDensity x * g.scalarCurvature x) =
      (∫ x in Set.Icc a b, g.volDensity x * g.diracLagrangian x) +
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (b i) y) * g.ehBoundaryVec (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            g.volDensity (i.insertNth (a i) y) * g.ehBoundaryVec (i.insertNth (a i) y) i)) := by
  have hg1 : g.IsSmooth 1 := fun a b => (hg a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hW1 : ∀ μ : Fin (n + 1), ContDiffOn ℝ 1 (fun y => g.ehBoundaryVec y μ) g.domain :=
    fun μ => g.contDiffOn_ehBoundaryVec (k := 1) (h11.symm ▸ hg) μ
  have hvol_cont : ContinuousOn g.volDensity (Set.Icc a b) :=
    (g.contDiffOn_volDensity hg1).continuousOn.mono hbox
  have hL_cont : ContinuousOn g.diracLagrangian (Set.Icc a b) :=
    (g.contDiffOn_diracLagrangian (k := 1) (h11.symm ▸ hg)).continuousOn.mono hbox
  have hdiv_cont :
      ContinuousOn (fun x => ∑ μ : Fin (n + 1), g.covDerivVector g.ehBoundaryVec μ μ x)
        (Set.Icc a b) := by
    have hdiv_c0 :
        ContDiffOn ℝ 0 (fun x => ∑ μ : Fin (n + 1), g.covDerivVector g.ehBoundaryVec μ μ x)
          g.domain := by
      refine ContDiffOn.sum fun μ _ => ?_
      unfold covDerivVector
      refine (contDiffOn_partialDeriv μ g.isOpen_domain (hW1 μ)).add (ContDiffOn.sum fun σ _ => ?_)
      have hchr : ContDiffOn ℝ 0 (g.christoffel μ μ σ) g.domain :=
        (g.contDiffOn_christoffel (k := 1) (h11.symm ▸ hg) μ μ σ).of_le (by norm_num)
      exact hchr.mul ((hW1 σ).of_le (by norm_num))
    exact hdiv_c0.continuousOn.mono hbox
  have hint_L : MeasureTheory.IntegrableOn (fun x => g.volDensity x * g.diracLagrangian x)
      (Set.Icc a b) :=
    (hvol_cont.mul hL_cont).integrableOn_Icc
  have hint_div :
      MeasureTheory.IntegrableOn
        (fun x => g.volDensity x * ∑ μ : Fin (n + 1), g.covDerivVector g.ehBoundaryVec μ μ x)
        (Set.Icc a b) :=
    (hvol_cont.mul hdiv_cont).integrableOn_Icc
  have hcongr :
      (∫ x in Set.Icc a b, g.volDensity x * g.scalarCurvature x) =
      (∫ x in Set.Icc a b,
        g.volDensity x * g.diracLagrangian x +
        g.volDensity x * ∑ μ : Fin (n + 1), g.covDerivVector g.ehBoundaryVec μ μ x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [g.scalarCurvature_eq_diracLagrangian_add_div (hbox hx) hg, mul_add]
  rw [hcongr, MeasureTheory.integral_add hint_L hint_div,
    g.integral_volDensity_divVector_box hle hbox hg1 hW1]

end BoxIntegration

section GibbonsHawkingYork

variable {n : ℕ} (g : MetricField (n + 1))

/-- Trace of the extrinsic curvature on a Gaussian-normal slice `x^0 = const`:
`K(x) = (1 / 2) * ∑_{i,j : Fin n} g^{i+1, j+1}(x) ∂_0 g_{i+1, j+1}(x)`. -/
noncomputable def extrinsicCurvatureTrace (x : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    g.inv x i.succ j.succ * partialDeriv 0 (fun y => g.val y i.succ j.succ) x

/-- Helper: in Gaussian-normal coordinates (`g_{00} = s` with `s^2 = 1`, `g_{0,i+1} = 0`),
the inverse metric satisfies `g^{00} = s` and `g^{0,i+1} = 0`. -/
private theorem inv_zero_of_gaussianNormal {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    {s : ℝ} (hs : s ^ 2 = 1)
    (h00 : ∀ y ∈ g.domain, g.val y 0 0 = s)
    (h0i : ∀ y ∈ g.domain, ∀ i : Fin n, g.val y 0 i.succ = 0)
    (ν : Fin (n + 1)) :
    g.inv x 0 ν = if (0 : Fin (n + 1)) = ν then s else 0 := by
  have hsum := g.sum_mul_inv hx 0 ν
  rw [Fin.sum_univ_succ] at hsum
  simp only [h00 x hx, h0i x hx, zero_mul, Finset.sum_const_zero, add_zero] at hsum
  have hmul := congrArg (fun t => s * t) hsum
  have hs2 : s * s = 1 := by nlinarith [hs]
  have hlhs : s * (s * g.inv x 0 ν) = g.inv x 0 ν := by rw [← mul_assoc, hs2, one_mul]
  rw [hlhs] at hmul
  rw [hmul]
  split_ifs <;> ring

/-- **Gibbons–Hawking–York identification on a Gaussian-normal boundary slice**:
when `g_{00} = s` (`s^2 = 1`) and `g_{0, i+1} = 0` on `g.domain`, the normal component of the
Einstein–Hilbert boundary vector field satisfies `W^0(x) = -2 s K(x)`, where `K(x)` is the
trace of the extrinsic curvature (`MetricField.extrinsicCurvatureTrace`). -/
theorem ehBoundaryVec_zero_of_gaussianNormal {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    {s : ℝ} (hs : s ^ 2 = 1)
    (h00 : ∀ y ∈ g.domain, g.val y 0 0 = s)
    (h0i : ∀ y ∈ g.domain, ∀ i : Fin n, g.val y 0 i.succ = 0) :
    g.ehBoundaryVec x 0 = -2 * s * g.extrinsicCurvatureTrace x := by
  have hinv0 : ∀ ν : Fin (n + 1), g.inv x 0 ν = if (0 : Fin (n + 1)) = ν then s else 0 :=
    g.inv_zero_of_gaussianNormal hx hs h00 h0i
  have hinv00 : g.inv x 0 0 = s := by simpa using hinv0 0
  have hinv0i : ∀ i : Fin n, g.inv x 0 i.succ = 0 := fun i => by
    simpa [(Fin.succ_ne_zero i).symm] using hinv0 i.succ
  have hinvi0 : ∀ i : Fin n, g.inv x i.succ 0 = 0 := fun i => by
    rw [g.inv_symm_apply hx i.succ 0, hinv0i i]
  have hd00 : ∀ μ : Fin (n + 1), partialDeriv μ (fun y => g.val y 0 0) x = 0 := fun μ => by
    rw [partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy => h00 y hy)]
    exact partialDeriv_const μ s x
  have hd0i : ∀ (μ : Fin (n + 1)) (i : Fin n),
      partialDeriv μ (fun y => g.val y 0 i.succ) x = 0 := fun μ i => by
    rw [partialDeriv_congr_on μ g.isOpen_domain hx (fun y hy => h0i y hy i)]
    exact partialDeriv_const μ 0 x
  have hdi0 : ∀ (μ : Fin (n + 1)) (i : Fin n),
      partialDeriv μ (fun y => g.val y i.succ 0) x = 0 := fun μ i => by
    rw [g.partialDeriv_val_symm hx μ i.succ 0, hd0i μ i]
  have hΓ000 : g.christoffel 0 0 0 x = 0 := by
    unfold christoffel christoffelLower
    rw [Fin.sum_univ_succ]
    simp [hinv00, hinv0i, hd00]
  have hΓ0ij : ∀ i j : Fin n,
      g.christoffel 0 i.succ j.succ x =
        -(1 / 2 : ℝ) * s * partialDeriv 0 (fun y => g.val y i.succ j.succ) x := by
    intro i j
    unfold christoffel christoffelLower
    rw [Fin.sum_univ_succ]
    simp only [hinv00, hinv0i, zero_mul, Finset.sum_const_zero, add_zero, hdi0]
    ring
  have hΓk0k : ∀ k : Fin n,
      g.christoffel k.succ 0 k.succ x =
        (1 / 2 : ℝ) * ∑ j : Fin n,
          g.inv x k.succ j.succ * partialDeriv 0 (fun y => g.val y k.succ j.succ) x := by
    intro k
    unfold christoffel christoffelLower
    rw [Fin.sum_univ_succ]
    simp only [hinvi0, zero_mul, zero_add, hd0i, add_zero, sub_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Evaluate `ehBoundaryVec x 0`.
  unfold ehBoundaryVec extrinsicCurvatureTrace
  have hterm1 :
      (∑ α : Fin (n + 1), ∑ β : Fin (n + 1), g.inv x α β * g.christoffel 0 α β x) =
      -(1 / 2 : ℝ) * s * ∑ i : Fin n, ∑ j : Fin n,
        g.inv x i.succ j.succ * partialDeriv 0 (fun y => g.val y i.succ j.succ) x := by
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [hinv00, hinv0i, hinvi0, hΓ000, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, hΓ0ij]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm2 :
      (∑ α : Fin (n + 1), ∑ β : Fin (n + 1), g.inv x 0 α * g.christoffel β α β x) =
      (1 / 2 : ℝ) * s * ∑ i : Fin n, ∑ j : Fin n,
        g.inv x i.succ j.succ * partialDeriv 0 (fun y => g.val y i.succ j.succ) x := by
    rw [Fin.sum_univ_succ]
    simp only [hinv00, hinv0i, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_succ]
    simp only [hΓ000, mul_zero, zero_add, hΓk0k]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hterm1, hterm2]
  ring

/-- Cancellation of the normal Einstein–Hilbert boundary flux by the Gibbons–Hawking–York
extrinsic curvature term `2 s K` on a Gaussian-normal slice. -/
theorem ehBoundaryVec_zero_add_ghy_eq_zero {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    {s : ℝ} (hs : s ^ 2 = 1)
    (h00 : ∀ y ∈ g.domain, g.val y 0 0 = s)
    (h0i : ∀ y ∈ g.domain, ∀ i : Fin n, g.val y 0 i.succ = 0) :
    g.ehBoundaryVec x 0 + 2 * s * g.extrinsicCurvatureTrace x = 0 := by
  rw [g.ehBoundaryVec_zero_of_gaussianNormal hx hs h00 h0i]
  ring

end GibbonsHawkingYork

end MetricField

end PseudoRiemannian
