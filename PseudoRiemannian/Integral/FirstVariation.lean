import PseudoRiemannian.Integral.PalatiniVariation
import PseudoRiemannian.Hypersurface.Lapse

/-!
# First variation of the Einstein–Hilbert action, Gibbons–Hawking–York term, and York split

This file imports `ParamCalculus` and `PalatiniVariation` (which establish the bulk + Palatini
boundary first variation `MetricFamily.firstVariation_ehDensity` and `MetricFamily.firstVariation_ehBox`)
and develops the `x^0 = const` hypersurface boundary analysis for a smooth one-parameter family
of hypersurface-orthogonal lapse metrics `LapseFamily m s`, establishing:

* **(a) First variation on `x^0 = const` faces**:
  * `LapseFamily.lapse_palatiniFace_eq` and `LapseFamily.lapse_palatiniFace_lorentzian`:
    on `x^0 = const` faces of a `LapseFamily m s`,
    `√|det g| w^0 = -2 s δ(√|det h| K) - s ∑_{i,j} π^{ij} δh_{ij}`
    (and for `s = -1`: `2 δ(√|det h| K) + ∑_{i,j} π^{ij} δh_{ij}`),
    where `π^{ij} = √|det h| (K^{ij} - K h^{ij})`.

* **(b) Gibbons–Hawking–York cancellation**:
  * `LapseFamily.eh_add_ghy_faceVariation` and `LapseFamily.eh_add_ghy_faceVariation_lorentzian`:
    adding the GHY density `2 s √|det h| K` (`-2 √|det h| K` for `s = -1`) leaves only the
    Dirichlet face variation `-s ∑_{i,j} π^{ij} δh_{ij}` (`∑_{i,j} π^{ij} δh_{ij}` for `s = -1`).

* **(c) York conformal–volume split in general slice dimension `m` (`m ≠ 0`)**:
  * `LapseFamily.york_split`:
    `∑_{i,j} π^{ij} δh_{ij} = √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij} - (2 (m - 1) / m) K δ√|det h|`.
  * `LapseFamily.york_split_4d`: specialization to 4D (`m = 3`) with coefficient `-4 / 3`.
  * `LapseFamily.eh_add_yorkGHY_faceVariation` and `LapseFamily.eh_add_yorkGHY_faceVariation_4d`:
    EH + `(1/m)` GHY (in 4D, EH + `(1/3)` GHY) has face variation depending only on
    `δ_conf h_{ij}` and `δK` (the `δ√|det h|` term cancels identically).

* **(d) One-parameter family EH + `g_wt` · GHY**:
  * `LapseFamily.eh_add_weightedGHY_faceVariation` and
    `LapseFamily.eh_add_weightedGHY_faceVariation_lorentzian`:
    exact face variation
    `2 (1 - g_wt) √|det h| δK + 2 (1/m - g_wt) K δ√|det h| + √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij}`
    for `s = -1` (and times `-s` in general).
-/

namespace PseudoRiemannian

open scoped ContDiff Matrix

/-! ### Parts (a)–(d) on `x^0 = const` hypersurfaces: `LapseFamily`, GHY, and York split -/

/-- A one-parameter family `λ ↦ (N(λ), h(λ))` of hypersurface-orthogonal lapse metrics
`ds² = s N(λ, x)² (dx⁰)² + h_{ij}(λ, x) dx^i dx^j` with `s² = 1` on a common open domain. -/
structure LapseFamily (m : ℕ) (s : ℝ) where
  /-- Normalization `s² = 1` (`s = -1` Lorentzian, `s = +1` Riemannian). -/
  hs : s ^ 2 = 1
  /-- The common open coordinate domain in `ℝ^{m+1}`. -/
  domain : Set (Fin (m + 1) → ℝ)
  /-- Openness of the coordinate domain. -/
  isOpen_domain : IsOpen domain
  /-- Lapse function `N(λ, x) > 0`. -/
  N : ℝ → (Fin (m + 1) → ℝ) → ℝ
  /-- Positivity of the lapse on `domain` for all `λ`. -/
  N_pos : ∀ lam, ∀ x ∈ domain, 0 < N lam x
  /-- Induced spatial metric `h_{ij}(λ, x)`. -/
  h : ℝ → (Fin (m + 1) → ℝ) → Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the spatial metric on `domain` for all `λ`. -/
  h_symm : ∀ lam, ∀ x ∈ domain, (h lam x).IsSymm
  /-- Non-degeneracy of the spatial metric on `domain` for all `λ`. -/
  h_det_ne_zero : ∀ lam, ∀ x ∈ domain, (h lam x).det ≠ 0

namespace LapseFamily

variable {m : ℕ} {s : ℝ} (lf : LapseFamily m s)

/-- The `LapseMetric m s` at parameter value `lam : ℝ`. -/
def atParam (lam : ℝ) : LapseMetric m s where
  hs := lf.hs
  domain := lf.domain
  isOpen_domain := lf.isOpen_domain
  N := lf.N lam
  N_pos := lf.N_pos lam
  h := lf.h lam
  h_symm := lf.h_symm lam
  h_det_ne_zero := lf.h_det_ne_zero lam

/-- The underlying ambient `MetricFamily (m + 1)`. -/
def toMetricFamily : MetricFamily (m + 1) where
  domain := lf.domain
  isOpen_domain := lf.isOpen_domain
  val := fun lam => (lf.atParam lam).toMetricField.val
  symm := fun lam => (lf.atParam lam).toMetricField.symm
  det_ne_zero := fun lam => (lf.atParam lam).toMetricField.det_ne_zero

/-- The slice volume density `√|det h(λ, x)|` at parameter `lam`. -/
noncomputable def sliceVolDensity (lam : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  ((lf.atParam lam).sliceMetric (x 0)).volDensity (Fin.tail x)

/-- Contravariant extrinsic curvature `K^{ij} = ∑_{a,b} h^{ia} h^{jb} K_{ab}` at `λ = 0`. -/
noncomputable def extCurvUpper (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m,
    (lf.atParam 0).hInv x i a * (lf.atParam 0).hInv x j b * (lf.atParam 0).extCurv a b x

/-- Canonical (ADM) boundary momentum density `π^{ij} = √|det h| (K^{ij} - K h^{ij})` at `λ = 0`. -/
noncomputable def canonicalMomentum (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  lf.sliceVolDensity 0 x *
    (lf.extCurvUpper i j x - (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j)

/-- Trace-free extrinsic curvature `σ^{ij} = K^{ij} - (1 / m) K h^{ij}` at `λ = 0`. -/
noncomputable def traceFreeExtCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  lf.extCurvUpper i j x - (1 / (m : ℝ)) * (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j

/-- Variation of the induced spatial metric `δh_{ij}(x) = (d/dλ)|_{λ=0} h_{ij}(λ, x)`. -/
noncomputable def deltaH (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => lf.h lam x i j

/-- Variation of the inverse spatial metric `δh^{ij}(x) = (d/dλ)|_{λ=0} h^{ij}(λ, x)`. -/
noncomputable def deltaHInv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (lf.atParam lam).hInv x i j

/-- Conformal (trace-free) metric variation:
`δ_conf h_{ij} = δh_{ij} - (1 / m) h_{ij} ∑_{k,l} h^{kl} δh_{kl}`. -/
noncomputable def deltaHConf (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  lf.deltaH i j x -
    (1 / (m : ℝ)) * lf.h 0 x i j *
      (∑ k : Fin m, ∑ l : Fin m, (lf.atParam 0).hInv x k l * lf.deltaH k l x)

/-- Variation of the slice volume density `δ(√|det h|)(x)`. -/
noncomputable def deltaSliceVolDensity (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => lf.sliceVolDensity lam x

/-- Variation of the extrinsic curvature `δK_{ij}(x)`. -/
noncomputable def deltaExtCurv (i j : Fin m) (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (lf.atParam lam).extCurv i j x

/-- Variation of the mean curvature `δK(x)`. -/
noncomputable def deltaMeanCurv (x : Fin (m + 1) → ℝ) : ℝ :=
  paramDeriv fun lam => (lf.atParam lam).meanCurv x

/-- The Gibbons–Hawking–York boundary density `2 s √|det h| K` at parameter `lam`. -/
noncomputable def ghyDensity (lam : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  2 * s * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x

/-! #### Differentiability helpers for `LapseFamily` -/

private theorem differentiableAt_param_N {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) :
    DifferentiableAt ℝ (fun lam => lf.N lam x) 0 := by
  have hg00 : DifferentiableAt ℝ (fun lam => s * (lf.N lam x) ^ 2) 0 := by
    have h := lf.toMetricFamily.differentiableAt_param_val hx hlf 0 0
    have heq : (fun lam => lf.toMetricFamily.val lam x 0 0) = fun lam => s * (lf.N lam x) ^ 2 := by
      ext lam; exact (lf.atParam lam).toMetricField_val_00 x
    rwa [heq] at h
  have hNsq : DifferentiableAt ℝ (fun lam => (lf.N lam x) ^ 2) 0 := by
    have hmul : (fun lam => (lf.N lam x) ^ 2) = fun lam => s * (s * (lf.N lam x) ^ 2) := by
      ext lam
      have hs2 : s * s = 1 := by simpa [sq] using lf.hs
      calc (lf.N lam x) ^ 2 = (s * s) * (lf.N lam x) ^ 2 := by rw [hs2, one_mul]
        _ = s * (s * (lf.N lam x) ^ 2) := by ring
    rw [hmul]; exact hg00.const_mul s
  have hN_eq : (fun lam => lf.N lam x) = fun lam => Real.sqrt ((lf.N lam x) ^ 2) := by
    ext lam; exact (Real.sqrt_sq (lf.N_pos lam x hx).le).symm
  rw [hN_eq]
  exact ((Real.hasDerivAt_sqrt (pow_ne_zero 2 (lf.N_pos 0 x hx).ne')).comp (0 : ℝ)
    hNsq.hasDerivAt).differentiableAt

private theorem differentiableAt_param_h {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => lf.h lam x i j) 0 := by
  have h := lf.toMetricFamily.differentiableAt_param_val hx hlf i.succ j.succ
  have heq : (fun lam => lf.toMetricFamily.val lam x i.succ j.succ) = fun lam => lf.h lam x i j := by
    ext lam; exact (lf.atParam lam).toMetricField_val_ij x i j
  rwa [heq] at h

private theorem differentiableAt_param_hInv {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => (lf.atParam lam).hInv x i j) 0 := by
  have h := lf.toMetricFamily.differentiableAt_param_inv hx hlf i.succ j.succ
  have heq : (fun lam => (lf.toMetricFamily.atParam lam).inv x i.succ j.succ) =
      fun lam => (lf.atParam lam).hInv x i j := by
    ext lam; exact (lf.atParam lam).toMetricField_inv_ij hx i j
  rwa [heq] at h

private theorem differentiableAt_inv_real {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h0 : g 0 ≠ 0) :
    DifferentiableAt ℝ (fun lam => (g lam)⁻¹) 0 :=
  (((contDiffAt_id (𝕜 := ℝ) (n := (1 : WithTop ℕ∞))).inv h0).differentiableAt one_ne_zero).comp 0 hg

private theorem deriv_div_real {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (h0 : g 0 ≠ 0) :
    deriv (fun lam => f lam / g lam) 0 =
      (deriv f 0 * g 0 - f 0 * deriv g 0) / (g 0) ^ 2 := by
  have hinv := differentiableAt_inv_real hg h0
  have h1 : deriv (fun lam => g lam * (g lam)⁻¹) 0 = 0 := by
    have hev : (fun lam => g lam * (g lam)⁻¹) =ᶠ[nhds 0] fun _ => (1 : ℝ) := by
      filter_upwards [hg.continuousAt.eventually_ne h0] with lam hlam
      exact mul_inv_cancel₀ hlam
    rw [hev.deriv_eq, deriv_const]
  rw [deriv_fun_mul hg hinv] at h1
  have hdinv : deriv (fun lam => (g lam)⁻¹) 0 = -deriv g 0 / (g 0) ^ 2 := by
    have h2 : deriv g 0 * (g 0)⁻¹ + g 0 * deriv (fun lam => (g lam)⁻¹) 0 = 0 := h1
    field_simp [h0] at h2 ⊢
    linarith
  have hdiv : (fun lam => f lam / g lam) = fun lam => f lam * (g lam)⁻¹ := by
    ext lam; exact div_eq_mul_inv _ _
  rw [hdiv, deriv_fun_mul hf hinv, hdinv]
  field_simp [h0]; ring

private theorem differentiableAt_param_extCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) (i j : Fin m) :
    DifferentiableAt ℝ (fun lam => (lf.atParam lam).extCurv i j x) 0 := by
  have hlf1 : lf.toMetricFamily.IsSmooth 1 := fun a b => (hlf a b).of_le (by norm_num)
  have h11 : (1 + 1 : WithTop ℕ∞) = 2 := by norm_num
  have hpd1 : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin (m + 1) → ℝ) => partialDeriv 0 (fun y => lf.h p.1 y i j) p.2)
      (Set.univ ×ˢ lf.domain) :=
    contDiffOn_joint_partialDeriv (f := fun lam y => lf.h lam y i j)
      lf.isOpen_domain (k := 1) (h11.symm ▸ hlf i.succ j.succ) 0
  have hpd_diff : DifferentiableAt ℝ (fun lam => partialDeriv 0 (fun y => lf.h lam y i j) x) 0 :=
    differentiableAt_param_of_joint_contDiffOn
      (f := fun lam y => partialDeriv 0 (fun z => lf.h lam z i j) y)
      lf.isOpen_domain hx hpd1
  have hinv_diff : DifferentiableAt ℝ (fun lam => 1 / (2 * lf.N lam x)) 0 := by
    have heq : (fun lam => 1 / (2 * lf.N lam x)) = fun lam => (2 * lf.N lam x)⁻¹ := by
      ext lam; exact one_div _
    rw [heq]
    exact differentiableAt_inv_real ((lf.differentiableAt_param_N hx hlf1).const_mul 2)
      (mul_ne_zero two_ne_zero (lf.N_pos 0 x hx).ne')
  exact hinv_diff.fun_mul hpd_diff

private theorem differentiableAt_param_meanCurv {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) :
    DifferentiableAt ℝ (fun lam => (lf.atParam lam).meanCurv x) 0 := by
  have hlf1 : lf.toMetricFamily.IsSmooth 1 := fun a b => (hlf a b).of_le (by norm_num)
  unfold LapseMetric.meanCurv LapseMetric.extCurvMixed
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (lf.differentiableAt_param_hInv hx hlf1 i j).fun_mul (lf.differentiableAt_param_extCurv hx hlf j i)

private theorem differentiableAt_param_sliceVolDensity {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) :
    DifferentiableAt ℝ (fun lam => lf.sliceVolDensity lam x) 0 := by
  have hslice_eq : (fun lam => lf.sliceVolDensity lam x) = fun lam => Real.sqrt |(lf.h lam x).det| := by
    ext lam
    simp [sliceVolDensity, LapseMetric.sliceMetric, atParam, MetricField.volDensity, Fin.cons_self_tail]
  rw [hslice_eq]
  exact differentiableAt_sqrt_abs_det (fun a b => lf.differentiableAt_param_h hx hlf a b)
    (lf.h_det_ne_zero 0 x hx)

/-- Symmetry `δh_{ij} = δh_{ji}` on `lf.domain`. -/
theorem deltaH_symm {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (i j : Fin m) :
    lf.deltaH i j x = lf.deltaH j i x := by
  unfold deltaH paramDeriv
  have heq : (fun lam => lf.h lam x i j) = fun lam => lf.h lam x j i := by
    ext lam; exact (lf.h_symm lam x hx).apply j i
  rw [heq]

/-- Variation of the inverse spatial metric: `δh^{ij} = -∑_{k,l} h^{ik} h^{jl} δh_{kl}`. -/
theorem deltaHInv_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) (i j : Fin m) :
    lf.deltaHInv i j x =
      -∑ k : Fin m, ∑ l : Fin m,
        (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x :=
  deriv_inv_eq (fun a b => lf.differentiableAt_param_h hx hlf a b)
    (fun a b => lf.differentiableAt_param_hInv hx hlf a b)
    (fun lam => lf.h_det_ne_zero lam x hx) (lf.h_symm 0 x hx) i j

/-- Variation of the slice volume density:
`δ(√|det h|) = (1 / 2) √|det h| ∑_{i,j} h^{ij} δh_{ij}`. -/
theorem deltaSliceVolDensity_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) :
    lf.deltaSliceVolDensity x =
      (1 / 2 : ℝ) * lf.sliceVolDensity 0 x *
        ∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaH i j x := by
  have hslice_eq : (fun lam => lf.sliceVolDensity lam x) = fun lam => Real.sqrt |(lf.h lam x).det| := by
    ext lam
    simp [sliceVolDensity, LapseMetric.sliceMetric, atParam, MetricField.volDensity, Fin.cons_self_tail]
  have h0 : lf.sliceVolDensity 0 x = Real.sqrt |(lf.h 0 x).det| := congrFun hslice_eq 0
  unfold deltaSliceVolDensity paramDeriv
  rw [hslice_eq, h0]
  exact deriv_sqrt_abs_det_eq (fun a b => lf.differentiableAt_param_h hx hlf a b)
    (lf.h_det_ne_zero 0 x hx) (fun a b => lf.deltaH_symm hx a b)

/-! #### Part (a) on `x^0 = const` faces -/

/-- **Palatini face density on a `x^0 = const` hypersurface** (general signature `s² = 1`):
`√|det g| w^0 = -2 s δ(√|det h| K) - s ∑_{i,j} π^{ij} δh_{ij}`. -/
theorem lapse_palatiniFace_eq {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x =
      -2 * s * deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 -
      s * ∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x := by
  have hlf1 : lf.toMetricFamily.IsSmooth 1 := fun a b => (hlf a b).of_le (by norm_num)
  have hN0 : lf.N 0 x ≠ 0 := (lf.N_pos 0 x hx).ne'
  -- Step 1: Simplify `palatiniVec 0 x` by canceling the `00` term.
  have hw0 :
      lf.toMetricFamily.palatiniVec 0 x =
        (∑ i : Fin m, ∑ j : Fin m,
          (lf.atParam 0).hInv x i j * lf.toMetricFamily.deltaChristoffel 0 i.succ j.succ x) -
        (s / (lf.N 0 x) ^ 2) * ∑ i : Fin m, lf.toMetricFamily.deltaChristoffel i.succ i.succ 0 x := by
    unfold MetricFamily.palatiniVec
    have ht1 :
        (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (lf.toMetricFamily.atParam 0).inv x α β * lf.toMetricFamily.deltaChristoffel 0 α β x) =
        (s / (lf.N 0 x) ^ 2) * lf.toMetricFamily.deltaChristoffel 0 0 0 x +
        ∑ i : Fin m, ∑ j : Fin m,
          (lf.atParam 0).hInv x i j * lf.toMetricFamily.deltaChristoffel 0 i.succ j.succ x := by
      rw [Fin.sum_univ_succ]
      simp_rw [Fin.sum_univ_succ]
      have h00 : (lf.toMetricFamily.atParam 0).inv x 0 0 = s / (lf.N 0 x) ^ 2 :=
        (lf.atParam 0).toMetricField_inv_00 hx
      have h0i : ∀ i : Fin m, (lf.toMetricFamily.atParam 0).inv x 0 i.succ = 0 :=
        fun i => (lf.atParam 0).toMetricField_inv_0i hx i
      have hi0 : ∀ i : Fin m, (lf.toMetricFamily.atParam 0).inv x i.succ 0 = 0 :=
        fun i => (lf.atParam 0).toMetricField_inv_i0 hx i
      have hij : ∀ i j : Fin m, (lf.toMetricFamily.atParam 0).inv x i.succ j.succ =
          (lf.atParam 0).hInv x i j := fun i j => (lf.atParam 0).toMetricField_inv_ij hx i j
      simp only [h00, h0i, hi0, hij, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have ht2 :
        (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
          (lf.toMetricFamily.atParam 0).inv x 0 β * lf.toMetricFamily.deltaChristoffel α α β x) =
        (s / (lf.N 0 x) ^ 2) * lf.toMetricFamily.deltaChristoffel 0 0 0 x +
        (s / (lf.N 0 x) ^ 2) * ∑ i : Fin m, lf.toMetricFamily.deltaChristoffel i.succ i.succ 0 x := by
      have h00 : (lf.toMetricFamily.atParam 0).inv x 0 0 = s / (lf.N 0 x) ^ 2 :=
        (lf.atParam 0).toMetricField_inv_00 hx
      have h0i : ∀ i : Fin m, (lf.toMetricFamily.atParam 0).inv x 0 i.succ = 0 :=
        fun i => (lf.atParam 0).toMetricField_inv_0i hx i
      simp_rw [Fin.sum_univ_succ, h00, h0i, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Finset.mul_sum]
    rw [ht1, ht2]; ring
  -- Step 2: Evaluate `δΓ^0_{i+1,j+1}` and `∑ i, δΓ^{i+1}_{i+1,0}` using `LapseMetric` Christoffels.
  have hδΓ0ij : ∀ i j : Fin m,
      lf.toMetricFamily.deltaChristoffel 0 i.succ j.succ x =
        -(s / lf.N 0 x) * lf.deltaExtCurv i j x +
        (s / (lf.N 0 x) ^ 2) * (lf.atParam 0).extCurv i j x * deriv (fun lam => lf.N lam x) 0 := by
    intro i j
    unfold MetricFamily.deltaChristoffel deltaExtCurv paramDeriv
    have heq : (fun lam => (lf.toMetricFamily.atParam lam).christoffel 0 i.succ j.succ x) =
        fun lam => (-s) * ((lf.atParam lam).extCurv i j x / lf.N lam x) := by
      ext lam
      have h := (lf.atParam lam).christoffel_0ij hx i j
      change (lf.atParam lam).toMetricField.christoffel 0 i.succ j.succ x =
        (-s) * ((lf.atParam lam).extCurv i j x / (lf.atParam lam).N x)
      rw [h]; ring
    have hdiv_diff : DifferentiableAt ℝ (fun lam => (lf.atParam lam).extCurv i j x / lf.N lam x) 0 := by
      have hmul : (fun lam => (lf.atParam lam).extCurv i j x / lf.N lam x) =
          fun lam => (lf.atParam lam).extCurv i j x * (lf.N lam x)⁻¹ := by
        ext lam; exact div_eq_mul_inv _ _
      rw [hmul]
      exact (lf.differentiableAt_param_extCurv hx hlf i j).fun_mul
        (differentiableAt_inv_real (lf.differentiableAt_param_N hx hlf1) hN0)
    rw [heq, deriv_const_mul (-s) hdiv_diff,
      deriv_div_real (lf.differentiableAt_param_extCurv hx hlf i j)
        (lf.differentiableAt_param_N hx hlf1) hN0]
    field_simp [hN0]; ring
  have hδΓi0 :
      (∑ i : Fin m, lf.toMetricFamily.deltaChristoffel i.succ i.succ 0 x) =
        deriv (fun lam => lf.N lam x) 0 * (lf.atParam 0).meanCurv x +
        lf.N 0 x * lf.deltaMeanCurv x := by
    have hsum_eq :
        (∑ i : Fin m, lf.toMetricFamily.deltaChristoffel i.succ i.succ 0 x) =
        deriv (fun lam => ∑ i : Fin m, (lf.toMetricFamily.atParam lam).christoffel i.succ i.succ 0 x) 0 := by
      unfold MetricFamily.deltaChristoffel paramDeriv
      rw [deriv_fun_sum fun i _ =>
        lf.toMetricFamily.differentiableAt_param_christoffel hx hlf i.succ i.succ 0]
    have hchr_eq :
        (fun lam => ∑ i : Fin m, (lf.toMetricFamily.atParam lam).christoffel i.succ i.succ 0 x) =
        fun lam => lf.N lam x * (lf.atParam lam).meanCurv x := by
      ext lam
      unfold LapseMetric.meanCurv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (lf.atParam lam).christoffel_ij0 hx i i
    rw [hsum_eq, hchr_eq, deriv_fun_mul (lf.differentiableAt_param_N hx hlf1)
      (lf.differentiableAt_param_meanCurv hx hlf)]
    rfl
  -- Step 3: Substitute into `w^0`; the `δN` terms cancel identically!
  have hw0_simp :
      lf.toMetricFamily.palatiniVec 0 x =
        -(s / lf.N 0 x) *
          ((∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x) +
            lf.deltaMeanCurv x) := by
    rw [hw0, hδΓi0]
    simp_rw [hδΓ0ij, mul_add, Finset.sum_add_distrib]
    have hK : (∑ i : Fin m, ∑ j : Fin m,
        (lf.atParam 0).hInv x i j * ((s / (lf.N 0 x) ^ 2) * (lf.atParam 0).extCurv i j x *
          deriv (fun lam => lf.N lam x) 0)) =
        (s / (lf.N 0 x) ^ 2) * (deriv (fun lam => lf.N lam x) 0 * (lf.atParam 0).meanCurv x) := by
      rw [(lf.atParam 0).meanCurv_eq_sum_hInv_extCurv x, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(lf.atParam 0).extCurv_symm hx i j]; ring
    have h1 : (∑ i : Fin m, ∑ j : Fin m,
        (lf.atParam 0).hInv x i j * (-(s / lf.N 0 x) * lf.deltaExtCurv i j x)) =
        -(s / lf.N 0 x) * ∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hK, h1]
    field_simp [hN0]; ring
  -- Step 4: Express `∑ h^{ij} δK_{ij}` via `δK` and `K^{ij} δh_{ij}`.
  have hδK :
      lf.deltaMeanCurv x =
        -(∑ i : Fin m, ∑ j : Fin m, lf.extCurvUpper i j x * lf.deltaH i j x) +
        (∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x) := by
    have h1 :
        lf.deltaMeanCurv x =
          (∑ i : Fin m, ∑ j : Fin m, lf.deltaHInv i j x * (lf.atParam 0).extCurv j i x) +
          (∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv j i x) := by
      unfold deltaMeanCurv paramDeriv LapseMetric.meanCurv LapseMetric.extCurvMixed
      rw [deriv_fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (lf.differentiableAt_param_hInv hx hlf1 i j).fun_mul (lf.differentiableAt_param_extCurv hx hlf j i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [deriv_fun_sum fun j _ =>
        (lf.differentiableAt_param_hInv hx hlf1 i j).fun_mul (lf.differentiableAt_param_extCurv hx hlf j i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ =>
        deriv_fun_mul (lf.differentiableAt_param_hInv hx hlf1 i j)
          (lf.differentiableAt_param_extCurv hx hlf j i)
    have h2 :
        (∑ i : Fin m, ∑ j : Fin m, lf.deltaHInv i j x * (lf.atParam 0).extCurv j i x) =
        -(∑ k : Fin m, ∑ l : Fin m, lf.extCurvUpper k l x * lf.deltaH k l x) := by
      simp_rw [lf.deltaHInv_eq hx hlf1, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      unfold extCurvUpper
      calc
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x *
              (lf.atParam 0).extCurv j i x
          = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
            (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x *
              (lf.atParam 0).extCurv j i x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
            (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x *
              (lf.atParam 0).extCurv j i x := Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin m, ∑ l : Fin m, ∑ j : Fin m,
            (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x *
              (lf.atParam 0).extCurv j i x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            (lf.atParam 0).hInv x i k * (lf.atParam 0).hInv x j l * lf.deltaH k l x *
              (lf.atParam 0).extCurv j i x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ l : Fin m,
            (∑ a : Fin m, ∑ b : Fin m,
              (lf.atParam 0).hInv x k a * (lf.atParam 0).hInv x l b *
                (lf.atParam 0).extCurv a b x) * lf.deltaH k l x := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [(lf.atParam 0).hInv_symm_apply hx a k, (lf.atParam 0).hInv_symm_apply hx b l,
              (lf.atParam 0).extCurv_symm hx b a]; ring
    have h3 :
        (∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv j i x) =
        ∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : lf.deltaExtCurv j i x = lf.deltaExtCurv i j x := by
        unfold deltaExtCurv paramDeriv
        have heq : (fun lam => (lf.atParam lam).extCurv j i x) =
            fun lam => (lf.atParam lam).extCurv i j x := by
          ext lam; exact (lf.atParam lam).extCurv_symm hx j i
        rw [heq]
      rw [hsym]
    rw [h1, h2, h3]
  -- Step 5: Assemble `√|det g| w^0` and compare with `-2 s δ(√|det h| K) - s π^{ij} δh_{ij}`.
  have hvol : (lf.atParam 0).toMetricField.volDensity x = lf.N 0 x * lf.sliceVolDensity 0 x :=
    (lf.atParam 0).volDensity_eq hx
  have hδvK :
      deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 =
        lf.deltaSliceVolDensity x * (lf.atParam 0).meanCurv x +
        lf.sliceVolDensity 0 x * lf.deltaMeanCurv x :=
    deriv_fun_mul (lf.differentiableAt_param_sliceVolDensity hx hlf1)
      (lf.differentiableAt_param_meanCurv hx hlf)
  have hπ :
      (∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x) =
        lf.sliceVolDensity 0 x * (∑ i : Fin m, ∑ j : Fin m, lf.extCurvUpper i j x * lf.deltaH i j x) -
        2 * (lf.atParam 0).meanCurv x * lf.deltaSliceVolDensity x := by
    unfold canonicalMomentum
    rw [lf.deltaSliceVolDensity_eq hx hlf1]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hA : (∑ i : Fin m, ∑ j : Fin m, lf.sliceVolDensity 0 x * lf.extCurvUpper i j x * lf.deltaH i j x) =
        lf.sliceVolDensity 0 x * ∑ i : Fin m, ∑ j : Fin m, lf.extCurvUpper i j x * lf.deltaH i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB : (∑ i : Fin m, ∑ j : Fin m,
        lf.sliceVolDensity 0 x * ((lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j) * lf.deltaH i j x) =
        lf.sliceVolDensity 0 x * (lf.atParam 0).meanCurv x *
          ∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaH i j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB]; ring
  rw [hvol, hw0_simp, hδvK, hπ]
  have hcancel : lf.N 0 x * lf.sliceVolDensity 0 x * (-(s / lf.N 0 x) *
      ((∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x) +
        lf.deltaMeanCurv x)) =
      -s * lf.sliceVolDensity 0 x *
        ((∑ i : Fin m, ∑ j : Fin m, (lf.atParam 0).hInv x i j * lf.deltaExtCurv i j x) +
          lf.deltaMeanCurv x) := by
    field_simp [hN0]
  rw [hcancel, hδK]
  ring

/-- Lorentzian (`s = -1`) specialization of `lapse_palatiniFace_eq`:
`√|det g| w^0 = 2 δ(√|det h| K) + ∑_{i,j} π^{ij} δh_{ij}`. -/
theorem lapse_palatiniFace_lorentzian (lf : LapseFamily m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (hlf : lf.toMetricFamily.IsSmooth 2) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x =
      2 * deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 +
      ∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x := by
  rw [lf.lapse_palatiniFace_eq hx hlf]; ring

/-! #### Part (b): Gibbons–Hawking–York cancellation -/

/-- **Gibbons–Hawking–York boundary cancellation** (general `s² = 1`):
adding the GHY term `2 s √|det h| K` cancels `δ(√|det h| K)`, leaving only `-s ∑ π^{ij} δh_{ij}`. -/
theorem eh_add_ghy_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      deriv (fun lam => lf.ghyDensity lam x) 0 =
      -s * ∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x := by
  have hlf1 : lf.toMetricFamily.IsSmooth 1 := fun a b => (hlf a b).of_le (by norm_num)
  have hghy :
      deriv (fun lam => lf.ghyDensity lam x) 0 =
        2 * s * deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 := by
    have heq : (fun lam => lf.ghyDensity lam x) =
        fun lam => (2 * s) * (lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) := by
      ext lam; unfold ghyDensity; ring
    rw [heq, deriv_const_mul (2 * s) ((lf.differentiableAt_param_sliceVolDensity hx hlf1).fun_mul
      (lf.differentiableAt_param_meanCurv hx hlf))]
  rw [lf.lapse_palatiniFace_eq hx hlf, hghy]; ring

/-- Lorentzian (`s = -1`) GHY cancellation:
`√|det g| w^0 + δ(-2 √|det h| K) = ∑_{i,j} π^{ij} δh_{ij}`. -/
theorem eh_add_ghy_faceVariation_lorentzian (lf : LapseFamily m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (hlf : lf.toMetricFamily.IsSmooth 2) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      deriv (fun lam => -2 * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 =
      ∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x := by
  have h := lf.eh_add_ghy_faceVariation hx hlf
  have hghy : (fun lam => lf.ghyDensity lam x) =
      fun lam => -2 * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x := by
    ext lam; unfold ghyDensity; ring
  rw [hghy] at h
  linarith

/-! #### Part (c): York conformal–volume split in general slice dimension `m` -/

/-- Trace-freeness of `σ^{ij}`: `∑_{i,j} h_{ij} σ^{ij} = 0` when `m ≠ 0`. -/
theorem traceFreeExtCurv_trace_zero {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (hm : m ≠ 0) :
    ∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * lf.traceFreeExtCurv i j x = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold traceFreeExtCurv
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 :
      (∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * lf.extCurvUpper i j x) =
      (lf.atParam 0).meanCurv x := by
    unfold extCurvUpper LapseMetric.meanCurv LapseMetric.extCurvMixed
    calc
      ∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j *
          ∑ a : Fin m, ∑ b : Fin m,
            (lf.atParam 0).hInv x i a * (lf.atParam 0).hInv x j b * (lf.atParam 0).extCurv a b x
        = ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m,
            (∑ i : Fin m, lf.h 0 x j i * (lf.atParam 0).hInv x i a) *
              ((lf.atParam 0).hInv x j b * (lf.atParam 0).extCurv a b x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsym : lf.h 0 x i j = lf.h 0 x j i := (lf.atParam 0).h_symm_apply hx i j
          rw [hsym]; ring
      _ = ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m,
            (if j = a then (1 : ℝ) else 0) *
              ((lf.atParam 0).hInv x j b * (lf.atParam 0).extCurv a b x) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by
              have hinv : ∑ i : Fin m, lf.h 0 x j i * (lf.atParam 0).hInv x i a =
                  if j = a then 1 else 0 := (lf.atParam 0).sum_h_mul_hInv hx j a
              rw [hinv]
      _ = ∑ j : Fin m, ∑ b : Fin m, (lf.atParam 0).hInv x j b * (lf.atParam 0).extCurv b j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [(lf.atParam 0).extCurv_symm hx j b]
  have h2 :
      (∑ i : Fin m, ∑ j : Fin m,
        lf.h 0 x i j * ((1 / (m : ℝ)) * (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j)) =
      (lf.atParam 0).meanCurv x := by
    have htr : ∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * (lf.atParam 0).hInv x j i = (m : ℝ) := by
      have : ∀ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * (lf.atParam 0).hInv x j i = 1 := fun i => by
        have h := (lf.atParam 0).sum_h_mul_hInv hx i i
        simpa [atParam] using h
      simp [this]
    calc
      ∑ i : Fin m, ∑ j : Fin m,
          lf.h 0 x i j * ((1 / (m : ℝ)) * (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j)
        = (1 / (m : ℝ)) * (lf.atParam 0).meanCurv x *
            ∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * (lf.atParam 0).hInv x j i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [(lf.atParam 0).hInv_symm_apply hx i j]; ring
      _ = (1 / (m : ℝ)) * (lf.atParam 0).meanCurv x * (m : ℝ) := by rw [htr]
      _ = (lf.atParam 0).meanCurv x := by field_simp [hmR]
  rw [h1, h2, sub_self]

/-- Contraction of the trace-free extrinsic curvature `σ^{ij}` with `δh_{ij}` equals its
contraction with the conformal variation `δ_conf h_{ij}`. -/
theorem sum_traceFreeExtCurv_mul_deltaHConf {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (hm : m ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x) =
      ∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaH i j x := by
  unfold deltaHConf
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hzero :
      (∑ i : Fin m, ∑ j : Fin m,
        lf.traceFreeExtCurv i j x *
          ((1 / (m : ℝ)) * lf.h 0 x i j *
            ∑ k : Fin m, ∑ l : Fin m, (lf.atParam 0).hInv x k l * lf.deltaH k l x)) = 0 := by
    have hfactor :
        (∑ i : Fin m, ∑ j : Fin m,
          lf.traceFreeExtCurv i j x *
            ((1 / (m : ℝ)) * lf.h 0 x i j *
              ∑ k : Fin m, ∑ l : Fin m, (lf.atParam 0).hInv x k l * lf.deltaH k l x)) =
        ((1 / (m : ℝ)) * ∑ k : Fin m, ∑ l : Fin m, (lf.atParam 0).hInv x k l * lf.deltaH k l x) *
          (∑ i : Fin m, ∑ j : Fin m, lf.h 0 x i j * lf.traceFreeExtCurv i j x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, lf.traceFreeExtCurv_trace_zero hx hm, mul_zero]
  rw [hzero, sub_zero]

/-- **York conformal–volume split** in general slice dimension `m ≠ 0`:
`∑_{i,j} π^{ij} δh_{ij} = √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij} - (2 (m - 1) / m) K δ√|det h|`. -/
theorem york_split {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) (hm : m ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m, lf.canonicalMomentum i j x * lf.deltaH i j x) =
      lf.sliceVolDensity 0 x *
        (∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x) -
      (2 * ((m : ℝ) - 1) / (m : ℝ)) * (lf.atParam 0).meanCurv x * lf.deltaSliceVolDensity x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [lf.sum_traceFreeExtCurv_mul_deltaHConf hx hm, lf.deltaSliceVolDensity_eq hx hlf]
  unfold canonicalMomentum traceFreeExtCurv
  have hexp : ∀ i j : Fin m,
      lf.sliceVolDensity 0 x *
          (lf.extCurvUpper i j x - (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j) *
          lf.deltaH i j x =
        lf.sliceVolDensity 0 x *
          ((lf.extCurvUpper i j x -
            (1 / (m : ℝ)) * (lf.atParam 0).meanCurv x * (lf.atParam 0).hInv x i j) *
            lf.deltaH i j x) -
        (((m : ℝ) - 1) / (m : ℝ)) * (lf.atParam 0).meanCurv x * lf.sliceVolDensity 0 x *
          ((lf.atParam 0).hInv x i j * lf.deltaH i j x) := by
    intro i j; field_simp [hmR]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **4D York split** (`m = 3`, ambient dimension `4`):
`∑_{i,j} π^{ij} δh_{ij} = √|det h| ∑_{i,j} σ^{ij} δ_conf h_{ij} - (4 / 3) K δ√|det h|`. -/
theorem york_split_4d (lf : LapseFamily 3 s) {x : Fin 4 → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, lf.canonicalMomentum i j x * lf.deltaH i j x) =
      lf.sliceVolDensity 0 x *
        (∑ i : Fin 3, ∑ j : Fin 3, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x) -
      (4 / 3 : ℝ) * (lf.atParam 0).meanCurv x * lf.deltaSliceVolDensity x := by
  have h := lf.york_split hx hlf (by decide : (3 : ℕ) ≠ 0)
  norm_num at h
  exact h

/-! #### Part (d): One-parameter family EH + `g_wt` · GHY and York (`g_wt = 1/m`) cancellation -/

/-- **One-parameter family EH + `g_wt` · GHY face variation** (general `s² = 1`, `m ≠ 0`):
`√|det g| w^0 + g_wt δ(2 s √|det h| K) = -s (2 (1 - g_wt) √|det h| δK + 2 (1/m - g_wt) K δ√|det h| + √|det h| ∑ σ^{ij} δ_conf h_{ij})`. -/
theorem eh_add_weightedGHY_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) (hm : m ≠ 0) (g_wt : ℝ) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      g_wt * deriv (fun lam => lf.ghyDensity lam x) 0 =
      -s * (2 * (1 - g_wt) * lf.sliceVolDensity 0 x * lf.deltaMeanCurv x +
        2 * (1 / (m : ℝ) - g_wt) * (lf.atParam 0).meanCurv x * lf.deltaSliceVolDensity x +
        lf.sliceVolDensity 0 x *
          ∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x) := by
  have hlf1 : lf.toMetricFamily.IsSmooth 1 := fun a b => (hlf a b).of_le (by norm_num)
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hghy :
      deriv (fun lam => lf.ghyDensity lam x) 0 =
        2 * s * deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 := by
    have heq : (fun lam => lf.ghyDensity lam x) =
        fun lam => (2 * s) * (lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) := by
      ext lam; unfold ghyDensity; ring
    rw [heq, deriv_const_mul (2 * s) ((lf.differentiableAt_param_sliceVolDensity hx hlf1).fun_mul
      (lf.differentiableAt_param_meanCurv hx hlf))]
  have hδvK :
      deriv (fun lam => lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 =
        lf.deltaSliceVolDensity x * (lf.atParam 0).meanCurv x +
        lf.sliceVolDensity 0 x * lf.deltaMeanCurv x :=
    deriv_fun_mul (lf.differentiableAt_param_sliceVolDensity hx hlf1)
      (lf.differentiableAt_param_meanCurv hx hlf)
  rw [lf.lapse_palatiniFace_eq hx hlf, hghy, hδvK, lf.york_split hx hlf1 hm]
  field_simp [hmR]; ring

/-- **Lorentzian (`s = -1`) one-parameter family EH + `g_wt` · GHY face variation**:
`√|det g| w^0 + g_wt δ(-2 √|det h| K) = 2 (1 - g_wt) √|det h| δK + 2 (1/m - g_wt) K δ√|det h| + √|det h| ∑ σ^{ij} δ_conf h_{ij}`. -/
theorem eh_add_weightedGHY_faceVariation_lorentzian (lf : LapseFamily m (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain) (hlf : lf.toMetricFamily.IsSmooth 2)
    (hm : m ≠ 0) (g_wt : ℝ) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      g_wt * deriv (fun lam => -2 * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 =
      2 * (1 - g_wt) * lf.sliceVolDensity 0 x * lf.deltaMeanCurv x +
      2 * (1 / (m : ℝ) - g_wt) * (lf.atParam 0).meanCurv x * lf.deltaSliceVolDensity x +
      lf.sliceVolDensity 0 x *
        ∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x := by
  have h := lf.eh_add_weightedGHY_faceVariation hx hlf hm g_wt
  have hghy : (fun lam => lf.ghyDensity lam x) =
      fun lam => -2 * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x := by
    ext lam; unfold ghyDensity; ring
  rw [hghy] at h
  linarith

/-- **York boundary action (`g_wt = 1 / m`)**: EH + `(1 / m)` GHY has face variation depending
only on `δ_conf h_{ij}` and `δK` (the `δ√|det h|` term cancels identically). -/
theorem eh_add_yorkGHY_faceVariation {x : Fin (m + 1) → ℝ} (hx : x ∈ lf.domain)
    (hlf : lf.toMetricFamily.IsSmooth 2) (hm : m ≠ 0) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      (1 / (m : ℝ)) * deriv (fun lam => lf.ghyDensity lam x) 0 =
      -s * (2 * (1 - 1 / (m : ℝ)) * lf.sliceVolDensity 0 x * lf.deltaMeanCurv x +
        lf.sliceVolDensity 0 x *
          ∑ i : Fin m, ∑ j : Fin m, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x) := by
  rw [lf.eh_add_weightedGHY_faceVariation hx hlf hm (1 / (m : ℝ))]
  ring

/-- **4D Lorentzian York boundary action (`m = 3`, `s = -1`, `g_wt = 1/3`)**:
EH + `(1 / 3)` GHY has face variation `(4 / 3) √|det h| δK + √|det h| ∑ σ^{ij} δ_conf h_{ij}`. -/
theorem eh_add_yorkGHY_faceVariation_4d (lf : LapseFamily 3 (-1))
    {x : Fin 4 → ℝ} (hx : x ∈ lf.domain) (hlf : lf.toMetricFamily.IsSmooth 2) :
    (lf.atParam 0).toMetricField.volDensity x * lf.toMetricFamily.palatiniVec 0 x +
      (1 / 3 : ℝ) * deriv (fun lam => -2 * lf.sliceVolDensity lam x * (lf.atParam lam).meanCurv x) 0 =
      (4 / 3 : ℝ) * lf.sliceVolDensity 0 x * lf.deltaMeanCurv x +
      lf.sliceVolDensity 0 x *
        ∑ i : Fin 3, ∑ j : Fin 3, lf.traceFreeExtCurv i j x * lf.deltaHConf i j x := by
  have h := lf.eh_add_weightedGHY_faceVariation_lorentzian hx hlf (by decide : (3 : ℕ) ≠ 0) (1 / 3 : ℝ)
  rw [h]
  norm_num

end LapseFamily

end PseudoRiemannian
