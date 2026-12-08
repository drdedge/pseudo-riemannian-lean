import PseudoRiemannian.Matter.StressEnergy
import PseudoRiemannian.Hypersurface.GeneralRaychaudhuri
import PseudoRiemannian.Frame.Coframe

/-!
# Classical Energy Conditions and Raychaudhuri Focusing

This file develops the four classical pointwise energy conditions for a `(0, 2)` tensor field `T`
on a pseudo-Riemannian `MetricField n`, their characterizations for standard matter models, and
the Raychaudhuri focusing theorem:

1. **Causal vector predicates and contractions** (`inner`, `IsNull`, `IsTimelike`, `IsCausal`,
   `contract02`, `fluxVec`).
2. **Energy conditions** (`SatisfiesNEC`, `SatisfiesWEC`, `SatisfiesSEC`, `SatisfiesDEC`) and
   basic implications (`SatisfiesWEC.toNEC`, `SatisfiesDEC.toWEC`, `SatisfiesDEC.toNEC`).
3. **Lorentzian reverse Cauchy–Schwarz** (`ReverseCauchySchwarz`), proved automatically for any
   Lorentzian `OrthonormalCoframe m g (-1)` and for any `LapseMetric m (-1)` with positive
   semidefinite spatial metric `h`.
4. **Perfect fluid characterizations**: `iff` theorems for NEC, WEC, SEC (general dimension
   `n ≥ 3` and 4D), and DEC (`perfectFluid_nec_iff`, `perfectFluid_wec_iff`,
   `perfectFluid_sec_iff`, `perfectFluid_sec_4d_iff`, `perfectFluid_dec_iff`).
5. **Minimally coupled scalar field**: NEC holds unconditionally (`scalarField_nec`), while WEC
   and DEC hold whenever `0 ≤ V (φ x)` on a Lorentzian orthonormal coframe
   (`scalarField_wec_of_nonneg_potential`, `scalarField_dec_of_nonneg_potential`).
6. **Raychaudhuri focusing theorem**: combining SEC with the Einstein field equations
   `G_{μν} = κ² T_{μν}` (`ricci_u_u_nonneg_of_sec`) and `MetricField.general_raychaudhuri` gives
   `u^μ ∂_μ θ ≤ -θ² / (n - 1)` for irrotational geodesic congruences
   (`raychaudhuri_focusing_of_sec`, `raychaudhuri_focusing_of_sec_orthonormal`).
-/

namespace PseudoRiemannian

open scoped ContDiff

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 1. Causal vector predicates and contractions -/

/-- The metric inner product of two tangent vectors `v, w` at `x`:
`g_x(v, w) = ∑ μ, ∑ ν, g_{μν}(x) v^μ w^ν`. -/
noncomputable def inner (x : Fin n → ℝ) (v w : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * v μ * w ν

/-- A vector `k` is null (lightlike) at `x` if `g_x(k, k) = 0`. -/
def IsNull (x : Fin n → ℝ) (k : Fin n → ℝ) : Prop :=
  g.inner x k k = 0

/-- A vector `v` is timelike at `x` (in mostly-plus signature) if `g_x(v, v) < 0`. -/
def IsTimelike (x : Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  g.inner x v v < 0

/-- A vector `v` is causal (timelike or null) at `x` if `g_x(v, v) ≤ 0`. -/
def IsCausal (x : Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  g.inner x v v ≤ 0

/-- Bilinear contraction of a `(0, 2)` tensor field `T` with tangent vectors `v, w` at `x`:
`T(v, w) = ∑ μ, ∑ ν, T_{μν}(x) v^μ w^ν`. -/
noncomputable def contract02 (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (v w : Fin n → ℝ) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, T μ ν x * v μ * w ν

/-- The energy-momentum flux vector `-T^μ_α v^α = -∑ ν α, g^{μν}(x) T_{να}(x) v^α`
associated to an observer/causal vector `v` at `x`. -/
noncomputable def fluxVec (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (v : Fin n → ℝ) (μ : Fin n) : ℝ :=
  -∑ ν : Fin n, ∑ α : Fin n, g.inv x μ ν * T ν α x * v α

/-- Symmetry of the metric inner product `g_x(v, w) = g_x(w, v)` on `g.domain`. -/
theorem inner_symm {x : Fin n → ℝ} (hx : x ∈ g.domain) (v w : Fin n → ℝ) :
    g.inner x v w = g.inner x w v := by
  unfold inner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [g.symm_apply hx ν μ]
  ring

/-- Linearity of `inner` in the left argument (addition). -/
theorem inner_add_left (x : Fin n → ℝ) (v₁ v₂ w : Fin n → ℝ) :
    g.inner x (fun μ => v₁ μ + v₂ μ) w = g.inner x v₁ w + g.inner x v₂ w := by
  unfold inner
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/-- Linearity of `inner` in the right argument (addition). -/
theorem inner_add_right (x : Fin n → ℝ) (v w₁ w₂ : Fin n → ℝ) :
    g.inner x v (fun μ => w₁ μ + w₂ μ) = g.inner x v w₁ + g.inner x v w₂ := by
  unfold inner
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Linearity of `inner` in the left argument (scalar multiplication). -/
theorem inner_smul_left (x : Fin n → ℝ) (c : ℝ) (v w : Fin n → ℝ) :
    g.inner x (fun μ => c * v μ) w = c * g.inner x v w := by
  unfold inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-- Linearity of `inner` in the right argument (scalar multiplication). -/
theorem inner_smul_right (x : Fin n → ℝ) (c : ℝ) (v w : Fin n → ℝ) :
    g.inner x v (fun μ => c * w μ) = c * g.inner x v w := by
  unfold inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

/-- Every null vector is causal. -/
theorem IsNull.isCausal {g : MetricField n} {x k : Fin n → ℝ} (hk : g.IsNull x k) :
    g.IsCausal x k :=
  le_of_eq hk

/-- Every timelike vector is causal. -/
theorem IsTimelike.isCausal {g : MetricField n} {x v : Fin n → ℝ} (hv : g.IsTimelike x v) :
    g.IsCausal x v :=
  le_of_lt hv

/-- A unit timelike vector field `u` satisfies `g_x(u(x), u(x)) = -1`. -/
theorem IsUnitTimelike.inner_self {g : MetricField n} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hu : g.IsUnitTimelike u x) :
    g.inner x (u x) (u x) = -1 :=
  hu

/-- A unit timelike vector field `u` is timelike at `x`. -/
theorem IsUnitTimelike.isTimelike {g : MetricField n} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hu : g.IsUnitTimelike u x) :
    g.IsTimelike x (u x) := by
  unfold IsTimelike
  rw [hu.inner_self]
  norm_num

/-- A unit timelike vector field `u` is causal at `x`. -/
theorem IsUnitTimelike.isCausal {g : MetricField n} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hu : g.IsUnitTimelike u x) :
    g.IsCausal x (u x) :=
  hu.isTimelike.isCausal

/-- Contracting a lowered vector `u_μ` with `v^μ` gives the inner product `g_x(u(x), v)`. -/
theorem sum_lowerVec_mul_eq_inner {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (u : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∑ μ : Fin n, g.lowerVec u μ x * v μ = g.inner x (u x) v := by
  unfold lowerVec inner
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [g.symm_apply hx ν μ]

/-! ### 2. Classical Energy Conditions and Implications -/

/-- **Null Energy Condition (NEC)**: `T_{μν} k^μ k^ν ≥ 0` for all null vectors `k` at `x`. -/
def SatisfiesNEC (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℝ, g.IsNull x k → 0 ≤ contract02 T x k k

/-- **Weak Energy Condition (WEC)**: `T_{μν} v^μ v^ν ≥ 0` for all causal vectors `v` at `x`. -/
def SatisfiesWEC (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, g.IsCausal x v → 0 ≤ contract02 T x v v

/-- **Strong Energy Condition (SEC)** (for `n ≥ 3`):
`T_{μν} v^μ v^ν - (1 / (n - 2)) (tr_g T) g_{μν} v^μ v^ν ≥ 0` for all timelike vectors `v` at `x`.
In 4D (`n = 4`), this is `T_{μν} v^μ v^ν - (1 / 2) (tr_g T) g_{μν} v^μ v^ν ≥ 0`. -/
def SatisfiesSEC (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, g.IsTimelike x v →
    0 ≤ contract02 T x v v - (1 / ((n : ℝ) - 2)) * g.traceTensor02 T x * g.inner x v v

/-- **Dominant Energy Condition (DEC)**: WEC holds, and for every causal vector `v`,
the energy-momentum flux vector `-T^μ_α v^α` is causal. -/
def SatisfiesDEC (T : Fin n → Fin n → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  g.SatisfiesWEC T x ∧ ∀ v : Fin n → ℝ, g.IsCausal x v → g.IsCausal x (g.fluxVec T x v)

/-- WEC implies NEC. -/
theorem SatisfiesWEC.toNEC {g : MetricField n} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : g.SatisfiesWEC T x) : g.SatisfiesNEC T x :=
  fun k hk => h k hk.isCausal

/-- DEC implies WEC. -/
theorem SatisfiesDEC.toWEC {g : MetricField n} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : g.SatisfiesDEC T x) : g.SatisfiesWEC T x :=
  h.1

/-- DEC implies NEC. -/
theorem SatisfiesDEC.toNEC {g : MetricField n} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (h : g.SatisfiesDEC T x) : g.SatisfiesNEC T x :=
  h.toWEC.toNEC

/-- **Lorentzian reverse Cauchy–Schwarz inequality** at `x`:
for any two causal vectors `v, w` at `x`, `g_x(v, v) * g_x(w, w) ≤ (g_x(v, w))²`. -/
def ReverseCauchySchwarz (x : Fin n → ℝ) : Prop :=
  ∀ v w : Fin n → ℝ, g.IsCausal x v → g.IsCausal x w →
    g.inner x v v * g.inner x w w ≤ (g.inner x v w) ^ 2

/-- Specialization of `ReverseCauchySchwarz` to a unit timelike vector `u`:
`-g_x(v, v) ≤ (g_x(u(x), v))²` for every causal vector `v`. -/
theorem ReverseCauchySchwarz.of_unitTimelike {g : MetricField n}
    {u : (Fin n → ℝ) → (Fin n → ℝ)} {x v : Fin n → ℝ}
    (hrcs : g.ReverseCauchySchwarz x) (hu : g.IsUnitTimelike u x) (hv : g.IsCausal x v) :
    -g.inner x v v ≤ (g.inner x (u x) v) ^ 2 := by
  have h := hrcs (u x) v hu.isCausal hv
  rw [hu.inner_self] at h
  linarith

end MetricField

/-! ### 3. Lorentzian Reverse Cauchy–Schwarz for Orthonormal Coframes and Lapse Metrics -/

/-- Purely algebraic Lorentzian reverse Cauchy–Schwarz lemma:
if `0 ≤ su ≤ u0²`, `0 ≤ sv ≤ v0²`, and `p² ≤ su * sv`, then
`(u0² - su) * (v0² - sv) ≤ (-u0 * v0 + p)²`. -/
private theorem lorentzian_reverse_cauchy_schwarz_aux {u0 v0 su sv p : ℝ}
    (hsu0 : 0 ≤ su) (hsv0 : 0 ≤ sv) (hsu : su ≤ u0 ^ 2) (hsv : sv ≤ v0 ^ 2)
    (hp : p ^ 2 ≤ su * sv) :
    (u0 ^ 2 - su) * (v0 ^ 2 - sv) ≤ (-u0 * v0 + p) ^ 2 := by
  have hru : Real.sqrt su ≤ |u0| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsu
  have hrv : Real.sqrt sv ≤ |v0| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsv
  have habs_p : |p| ≤ Real.sqrt su * Real.sqrt sv := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hsu0]
    exact Real.sqrt_le_sqrt hp
  have hprod : Real.sqrt su * Real.sqrt sv ≤ |u0| * |v0| :=
    mul_le_mul hru hrv (Real.sqrt_nonneg _) (abs_nonneg _)
  have hdiff_nonneg : 0 ≤ |u0| * |v0| - Real.sqrt su * Real.sqrt sv := sub_nonneg.mpr hprod
  have htri : |u0| * |v0| - Real.sqrt su * Real.sqrt sv ≤ |-u0 * v0 + p| := by
    have h1 : |-u0 * v0| - |p| ≤ |-u0 * v0 + p| := by
      have hsub := abs_sub_abs_le_abs_sub (-u0 * v0) (-p)
      simpa [sub_neg_eq_add, abs_neg] using hsub
    have h2 : |-u0 * v0| = |u0| * |v0| := by rw [abs_mul, abs_neg]
    linarith
  have hsq1 : (|u0| * |v0| - Real.sqrt su * Real.sqrt sv) ^ 2 ≤ (-u0 * v0 + p) ^ 2 := by
    calc
      (|u0| * |v0| - Real.sqrt su * Real.sqrt sv) ^ 2
        ≤ |-u0 * v0 + p| ^ 2 := sq_le_sq' (by linarith) htri
      _ = (-u0 * v0 + p) ^ 2 := sq_abs _
  have hsq2 : (u0 ^ 2 - su) * (v0 ^ 2 - sv) ≤ (|u0| * |v0| - Real.sqrt su * Real.sqrt sv) ^ 2 := by
    have hnonneg : 0 ≤ (|u0| * Real.sqrt sv - |v0| * Real.sqrt su) ^ 2 := sq_nonneg _
    have hsu_eq : Real.sqrt su ^ 2 = su := Real.sq_sqrt hsu0
    have hsv_eq : Real.sqrt sv ^ 2 = sv := Real.sq_sqrt hsv0
    have hu0_eq : |u0| ^ 2 = u0 ^ 2 := sq_abs u0
    have hv0_eq : |v0| ^ 2 = v0 ^ 2 := sq_abs v0
    nlinarith [hnonneg, hsu_eq, hsv_eq, hu0_eq, hv0_eq]
  exact hsq2.trans hsq1

namespace OrthonormalCoframe

variable {m : ℕ} {g : MetricField (m + 1)}

/-- Metric inner product expressed in terms of orthonormal coframe components
`V a = ∑ μ, e^a_μ v^μ`. -/
theorem inner_eq_frame (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ g.domain) (v w : Fin (m + 1) → ℝ) :
    g.inner x v w =
      -(∑ μ : Fin (m + 1), e.coframe x 0 μ * v μ) *
          (∑ ν : Fin (m + 1), e.coframe x 0 ν * w ν) +
        ∑ i : Fin m,
          (∑ μ : Fin (m + 1), e.coframe x i.succ μ * v μ) *
          (∑ ν : Fin (m + 1), e.coframe x i.succ ν * w ν) := by
  unfold MetricField.inner
  have hstep :
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), g.val x μ ν * v μ * w ν =
        ∑ a : Fin (m + 1), sigDiag m (-1) a *
          (∑ μ : Fin (m + 1), e.coframe x a μ * v μ) *
          (∑ ν : Fin (m + 1), e.coframe x a ν * w ν) := by
    calc
      ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), g.val x μ ν * v μ * w ν
        = ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), ∑ a : Fin (m + 1),
            sigDiag m (-1) a * (e.coframe x a μ * v μ) * (e.coframe x a ν * w ν) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [e.metric_eq x hx μ ν, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin (m + 1), ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1),
            sigDiag m (-1) a * (e.coframe x a μ * v μ) * (e.coframe x a ν * w ν) := by
          conv_lhs =>
            arg 2; ext μ
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ a : Fin (m + 1), sigDiag m (-1) a *
            (∑ μ : Fin (m + 1), e.coframe x a μ * v μ) *
            (∑ ν : Fin (m + 1), e.coframe x a ν * w ν) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hstep, Fin.sum_univ_succ]
  simp only [sigDiag_zero, sigDiag_succ, one_mul, neg_mul]

/-- Every metric admitting a Lorentzian orthonormal coframe satisfies the reverse Cauchy–Schwarz
inequality on `g.domain`. -/
theorem reverseCauchySchwarz (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ g.domain) :
    g.ReverseCauchySchwarz x := by
  intro v w hv hw
  obtain ⟨V, hV⟩ : ∃ V : Fin (m + 1) → ℝ,
      ∀ a, V a = ∑ μ : Fin (m + 1), e.coframe x a μ * v μ := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin (m + 1) → ℝ,
      ∀ a, W a = ∑ ν : Fin (m + 1), e.coframe x a ν * w ν := ⟨_, fun _ => rfl⟩
  have hvv : g.inner x v v = -(V 0) ^ 2 + ∑ i : Fin m, (V i.succ) ^ 2 := by
    rw [e.inner_eq_frame hx v v]
    simp_rw [← hV, sq, neg_mul]
  have hww : g.inner x w w = -(W 0) ^ 2 + ∑ i : Fin m, (W i.succ) ^ 2 := by
    rw [e.inner_eq_frame hx w w]
    simp_rw [← hW, sq, neg_mul]
  have hvw : g.inner x v w = -V 0 * W 0 + ∑ i : Fin m, V i.succ * W i.succ := by
    rw [e.inner_eq_frame hx v w]
    simp_rw [← hV, ← hW]
  have hsu0 : 0 ≤ ∑ i : Fin m, (V i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsv0 : 0 ≤ ∑ i : Fin m, (W i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsu : ∑ i : Fin m, (V i.succ) ^ 2 ≤ (V 0) ^ 2 := by
    unfold MetricField.IsCausal at hv
    linarith
  have hsv : ∑ i : Fin m, (W i.succ) ^ 2 ≤ (W 0) ^ 2 := by
    unfold MetricField.IsCausal at hw
    linarith
  have hcs : (∑ i : Fin m, V i.succ * W i.succ) ^ 2 ≤
      (∑ i : Fin m, (V i.succ) ^ 2) * (∑ i : Fin m, (W i.succ) ^ 2) := by
    have hlag : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (V i.succ * W j.succ - V j.succ * W i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp :
        ∑ i : Fin m, ∑ j : Fin m, (V i.succ * W j.succ - V j.succ * W i.succ) ^ 2 =
          2 * ((∑ i : Fin m, (V i.succ) ^ 2) * (∑ i : Fin m, (W i.succ) ^ 2) -
            (∑ i : Fin m, V i.succ * W i.succ) ^ 2) := by
      have hterm : ∀ i j : Fin m,
          (V i.succ * W j.succ - V j.succ * W i.succ) ^ 2 =
            (V i.succ) ^ 2 * (W j.succ) ^ 2 -
            2 * ((V i.succ * W i.succ) * (V j.succ * W j.succ)) +
            (V j.succ) ^ 2 * (W i.succ) ^ 2 := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin m, (V i.succ) ^ 2 * (W j.succ) ^ 2 =
          (∑ i : Fin m, (V i.succ) ^ 2) * (∑ j : Fin m, (W j.succ) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((V i.succ * W i.succ) * (V j.succ * W j.succ)) =
          2 * (∑ i : Fin m, V i.succ * W i.succ) ^ 2 := by
        rw [sq]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h3 : ∑ i : Fin m, ∑ j : Fin m, (V j.succ) ^ 2 * (W i.succ) ^ 2 =
          (∑ i : Fin m, (V i.succ) ^ 2) * (∑ j : Fin m, (W j.succ) ^ 2) := by
        rw [Finset.sum_comm]; exact h1
      rw [h1, h2, h3]; ring
    linarith
  have haux := lorentzian_reverse_cauchy_schwarz_aux hsu0 hsv0 hsu hsv hcs
  have heq : (-(V 0) ^ 2 + ∑ i : Fin m, (V i.succ) ^ 2) *
      (-(W 0) ^ 2 + ∑ i : Fin m, (W i.succ) ^ 2) =
      ((V 0) ^ 2 - ∑ i : Fin m, (V i.succ) ^ 2) *
      ((W 0) ^ 2 - ∑ i : Fin m, (W i.succ) ^ 2) := by ring
  rw [hvv, hww, hvw, heq]
  exact haux

/-- On any Lorentzian spacetime of dimension `m + 1 ≥ 2` with an orthonormal coframe, for any
unit timelike vector `u` there exists a null vector `k` with `g_x(u(x), k) ≠ 0`. -/
theorem exists_null_inner_ne_zero (e : OrthonormalCoframe m g (-1)) (hm : 1 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : g.IsUnitTimelike u x) :
    ∃ k : Fin (m + 1) → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0 := by
  let i0 : Fin m := ⟨0, hm⟩
  let kPlus : Fin (m + 1) → ℝ := fun μ => e.frame x μ 0 + e.frame x μ i0.succ
  let kMinus : Fin (m + 1) → ℝ := fun μ => e.frame x μ 0 - e.frame x μ i0.succ
  have hk_inner : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      g.IsNull x (fun μ => e.frame x μ 0 + sgn * e.frame x μ i0.succ) := by
    intro sgn hsgn
    unfold MetricField.IsNull
    rw [g.inner_add_left, g.inner_add_right, g.inner_add_right,
        g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right]
    have h00 : g.inner x (fun μ => e.frame x μ 0) (fun μ => e.frame x μ 0) = -1 := by
      simpa [MetricField.inner] using e.sum_val_mul_frame_mul_frame hx 0 0
    have h11 : g.inner x (fun μ => e.frame x μ i0.succ) (fun μ => e.frame x μ i0.succ) = 1 := by
      simpa [MetricField.inner] using e.sum_val_mul_frame_mul_frame hx i0.succ i0.succ
    have h01 : g.inner x (fun μ => e.frame x μ 0) (fun μ => e.frame x μ i0.succ) = 0 := by
      have hne : (0 : Fin (m + 1)) ≠ i0.succ := (Fin.succ_ne_zero i0).symm
      simpa [MetricField.inner, hne] using e.sum_val_mul_frame_mul_frame hx 0 i0.succ
    have h10 : g.inner x (fun μ => e.frame x μ i0.succ) (fun μ => e.frame x μ 0) = 0 := by
      rw [g.inner_symm hx, h01]
    rw [h00, h11, h01, h10]
    nlinarith [hsgn]
  have hkPlus_null : g.IsNull x kPlus := by
    simpa [kPlus] using hk_inner 1 (by norm_num)
  have hkMinus_null : g.IsNull x kMinus := by
    have hfun : kMinus = fun μ => e.frame x μ 0 + (-1) * e.frame x μ i0.succ := by
      ext μ; simp [kMinus]; ring
    rw [hfun]
    exact hk_inner (-1) (by norm_num)
  by_cases h1 : g.inner x (u x) kPlus ≠ 0
  · exact ⟨kPlus, hkPlus_null, h1⟩
  · push Not at h1
    refine ⟨kMinus, hkMinus_null, ?_⟩
    intro h2
    have hsum : g.inner x (u x) kPlus + g.inner x (u x) kMinus =
        2 * g.inner x (u x) (fun μ => e.frame x μ 0) := by
      have hk1 : g.inner x (u x) kPlus =
          g.inner x (u x) (fun μ => e.frame x μ 0) +
          g.inner x (u x) (fun μ => e.frame x μ i0.succ) :=
        g.inner_add_right x (u x) _ _
      have hk2 : g.inner x (u x) kMinus =
          g.inner x (u x) (fun μ => e.frame x μ 0) +
          (-1) * g.inner x (u x) (fun μ => e.frame x μ i0.succ) := by
        have hfun : kMinus = fun μ => e.frame x μ 0 + (-1) * e.frame x μ i0.succ := by
          ext μ; simp [kMinus]; ring
        rw [hfun, g.inner_add_right, g.inner_smul_right]
      linarith
    have hu0 : g.inner x (u x) (fun μ => e.frame x μ 0) = 0 := by linarith
    have hu_frame : g.inner x (u x) (fun μ => e.frame x μ 0) =
        -(∑ μ : Fin (m + 1), e.coframe x 0 μ * u x μ) := by
      unfold MetricField.inner
      calc
        ∑ μ : Fin (m + 1), ∑ ν : Fin (m + 1), g.val x μ ν * u x μ * e.frame x ν 0
          = ∑ μ : Fin (m + 1), (∑ ν : Fin (m + 1), g.val x μ ν * e.frame x ν 0) * u x μ := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => by ring
        _ = ∑ μ : Fin (m + 1), (sigDiag m (-1) 0 * e.coframe x 0 μ) * u x μ := by
            refine Finset.sum_congr rfl fun μ _ => by rw [e.sum_val_mul_frame hx μ 0]
        _ = -(∑ μ : Fin (m + 1), e.coframe x 0 μ * u x μ) := by
            simp only [sigDiag_zero, neg_mul, one_mul, Finset.sum_neg_distrib]
    have hU0 : ∑ μ : Fin (m + 1), e.coframe x 0 μ * u x μ = 0 := by linarith
    have hu_norm := e.inner_eq_frame hx (u x) (u x)
    rw [hu.inner_self, hU0] at hu_norm
    have hnonneg : 0 ≤ ∑ i : Fin m,
        (∑ μ : Fin (m + 1), e.coframe x i.succ μ * u x μ) *
        (∑ ν : Fin (m + 1), e.coframe x i.succ ν * u x ν) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith

end OrthonormalCoframe

namespace LapseMetric

variable {m : ℕ}

/-- Every Lorentzian `LapseMetric m (-1)` with positive semidefinite spatial metric `h(x)`
satisfies the reverse Cauchy–Schwarz inequality on `lm.domain`. -/
theorem reverseCauchySchwarz (lm : LapseMetric m (-1)) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ lm.domain)
    (hh : ∀ w : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, lm.h x i j * w i * w j) :
    lm.toMetricField.ReverseCauchySchwarz x := by
  let B : (Fin m → ℝ) → (Fin m → ℝ) → ℝ :=
    fun a b => ∑ i : Fin m, ∑ j : Fin m, lm.h x i j * a i * b j
  have hB_symm : ∀ a b : Fin m → ℝ, B a b = B b a := by
    intro a b
    dsimp [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [lm.h_symm_apply hx j i]
    ring
  have hB_cs : ∀ a b : Fin m → ℝ, (B a b) ^ 2 ≤ B a a * B b b := by
    intro a b
    have hquad : ∀ t : ℝ, 0 ≤ B a a * t ^ 2 + 2 * B a b * t + B b b := by
      intro t
      have h0 := hh (fun i => t * a i + b i)
      have hexp :
          ∑ i : Fin m, ∑ j : Fin m, lm.h x i j * (t * a i + b i) * (t * a j + b j) =
            B a a * t ^ 2 + 2 * B a b * t + B b b := by
        have hba := hB_symm a b
        dsimp [B] at hba ⊢
        have hsplit : ∀ i j : Fin m,
            lm.h x i j * (t * a i + b i) * (t * a j + b j) =
              lm.h x i j * a i * a j * t ^ 2 +
              lm.h x i j * a i * b j * t +
              lm.h x i j * b i * a j * t +
              lm.h x i j * b i * b j := fun i j => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hba]
        ring
      linarith
    by_cases ha : B a a = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * B a b * t + B b b := fun t => by
        have := hquad t; rw [ha, zero_mul, zero_add] at this; exact this
      have hab0 : B a b = 0 := by
        by_contra hne
        have hneg := hlin (-(B b b + 1) / (2 * B a b))
        have h2ne : 2 * B a b ≠ 0 := mul_ne_zero two_ne_zero hne
        have hsimp : 2 * B a b * (-(B b b + 1) / (2 * B a b)) + B b b = -1 := by
          field_simp [h2ne]; ring
        linarith
      rw [ha, hab0]; norm_num
    · have ha_pos : 0 < B a a := lt_of_le_of_ne (hh a) (Ne.symm ha)
      have hmin := hquad (-B a b / B a a)
      have hsimp : B a a * (-B a b / B a a) ^ 2 + 2 * B a b * (-B a b / B a a) + B b b =
          (B a a * B b b - (B a b) ^ 2) / B a a := by
        field_simp [ha]; ring
      rw [hsimp] at hmin
      have hmul := mul_nonneg hmin ha_pos.le
      rw [div_mul_cancel₀ _ ha] at hmul
      linarith
  have hinner_eq : ∀ v w : Fin (m + 1) → ℝ,
      lm.toMetricField.inner x v w =
        -(lm.N x * v 0) * (lm.N x * w 0) + B (Fin.tail v) (Fin.tail w) := by
    intro v w
    unfold MetricField.inner
    rw [Fin.sum_univ_succ]
    have h0 : ∑ ν : Fin (m + 1), lm.toMetricField.val x 0 ν * v 0 * w ν =
        -(lm.N x * v 0) * (lm.N x * w 0) := by
      rw [Fin.sum_univ_succ]
      simp only [toMetricField_val_00, toMetricField_val_0i, zero_mul, Finset.sum_const_zero,
        add_zero]
      ring
    have hsp : ∑ i : Fin m, ∑ ν : Fin (m + 1),
        lm.toMetricField.val x i.succ ν * v i.succ * w ν =
        B (Fin.tail v) (Fin.tail w) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp [toMetricField_val_i0, toMetricField_val_ij, Fin.tail]
    rw [h0, hsp]
  intro v w hv hw
  have hvv : lm.toMetricField.inner x v v = -(lm.N x * v 0) ^ 2 + B (Fin.tail v) (Fin.tail v) := by
    rw [hinner_eq v v]; ring
  have hww : lm.toMetricField.inner x w w = -(lm.N x * w 0) ^ 2 + B (Fin.tail w) (Fin.tail w) := by
    rw [hinner_eq w w]; ring
  have hsu : B (Fin.tail v) (Fin.tail v) ≤ (lm.N x * v 0) ^ 2 := by
    unfold MetricField.IsCausal at hv; linarith
  have hsv : B (Fin.tail w) (Fin.tail w) ≤ (lm.N x * w 0) ^ 2 := by
    unfold MetricField.IsCausal at hw; linarith
  have haux := lorentzian_reverse_cauchy_schwarz_aux
    (hh (Fin.tail v)) (hh (Fin.tail w)) hsu hsv (hB_cs (Fin.tail v) (Fin.tail w))
  rw [hvv, hww, hinner_eq v w]
  linarith

end LapseMetric

namespace MetricField

variable {n : ℕ} (g : MetricField n)

/-! ### 4. Perfect Fluid Energy Condition Characterizations -/

/-- Contraction of the perfect fluid stress-energy tensor with `v`:
`T_{μν} v^μ v^ν = (ρ + p) (g(u, v))² + p g(v, v)`. -/
theorem contract02_perfectFluidStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (ρ p : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) :
    contract02 (g.perfectFluidStress ρ p u) x v v =
      (ρ x + p x) * (g.inner x (u x) v) ^ 2 + p x * g.inner x v v := by
  unfold contract02 perfectFluidStress
  have hsplit : ∀ μ ν : Fin n,
      ((ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x + p x * g.val x μ ν) * v μ * v ν =
        (ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x * v μ * v ν +
        p x * g.val x μ ν * v μ * v ν := fun μ ν => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 :
      ∑ μ : Fin n, ∑ ν : Fin n,
          (ρ x + p x) * g.lowerVec u μ x * g.lowerVec u ν x * v μ * v ν =
        (ρ x + p x) * (g.inner x (u x) v) ^ 2 := by
    rw [← g.sum_lowerVec_mul_eq_inner hx u v, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have h2 :
      ∑ μ : Fin n, ∑ ν : Fin n, p x * g.val x μ ν * v μ * v ν = p x * g.inner x v v := by
    unfold inner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [h1, h2]

/-- Energy-momentum flux vector of a perfect fluid:
`-T^μ_α v^α = -(ρ + p) g(u, v) u^μ - p v^μ`. -/
theorem fluxVec_perfectFluidStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (ρ p : (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → (Fin n → ℝ)) (v : Fin n → ℝ) (μ : Fin n) :
    g.fluxVec (g.perfectFluidStress ρ p u) x v μ =
      -(ρ x + p x) * g.inner x (u x) v * u x μ - p x * v μ := by
  unfold fluxVec perfectFluidStress
  have hsplit : ∀ ν α : Fin n,
      g.inv x μ ν * ((ρ x + p x) * g.lowerVec u ν x * g.lowerVec u α x + p x * g.val x ν α) * v α =
        g.inv x μ ν * ((ρ x + p x) * g.lowerVec u ν x * g.lowerVec u α x) * v α +
        g.inv x μ ν * (p x * g.val x ν α) * v α := fun ν α => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 :
      ∑ ν : Fin n, ∑ α : Fin n,
          g.inv x μ ν * ((ρ x + p x) * g.lowerVec u ν x * g.lowerVec u α x) * v α =
        (ρ x + p x) * g.inner x (u x) v * u x μ := by
    calc
      ∑ ν : Fin n, ∑ α : Fin n,
          g.inv x μ ν * ((ρ x + p x) * g.lowerVec u ν x * g.lowerVec u α x) * v α
        = (ρ x + p x) * ((∑ ν : Fin n, g.inv x μ ν * g.lowerVec u ν x) *
            (∑ α : Fin n, g.lowerVec u α x * v α)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = (ρ x + p x) * (u x μ * g.inner x (u x) v) := by
          rw [g.sum_inv_mul_lowerVec hx u μ, g.sum_lowerVec_mul_eq_inner hx u v]
      _ = (ρ x + p x) * g.inner x (u x) v * u x μ := by ring
  have h2 :
      ∑ ν : Fin n, ∑ α : Fin n, g.inv x μ ν * (p x * g.val x ν α) * v α = p x * v μ := by
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin n, ∑ ν : Fin n, g.inv x μ ν * (p x * g.val x ν α) * v α
        = ∑ α : Fin n, (∑ ν : Fin n, g.inv x μ ν * g.val x ν α) * (p x * v α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ α : Fin n, (if μ = α then (1 : ℝ) else 0) * (p x * v α) := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx μ α]
      _ = p x * v μ := by simp
  rw [h1, h2]
  ring

/-- Squared norm of the perfect fluid energy-momentum flux vector:
`g(J, J) = (p² - ρ²) (g(u, v))² + p² g(v, v)`. -/
theorem inner_fluxVec_perfectFluidStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (v : Fin n → ℝ) :
    g.inner x (g.fluxVec (g.perfectFluidStress ρ p u) x v)
      (g.fluxVec (g.perfectFluidStress ρ p u) x v) =
      (p x ^ 2 - ρ x ^ 2) * (g.inner x (u x) v) ^ 2 + p x ^ 2 * g.inner x v v := by
  let a : ℝ := -(ρ x + p x) * g.inner x (u x) v
  let b : ℝ := -p x
  have hJ : g.fluxVec (g.perfectFluidStress ρ p u) x v =
      fun μ => a * u x μ + b * v μ := by
    ext μ
    rw [g.fluxVec_perfectFluidStress hx ρ p u v μ]
    dsimp [a, b]
    ring
  rw [hJ, g.inner_add_left, g.inner_add_right, g.inner_add_right,
      g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right,
      g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right,
      hu.inner_self, g.inner_symm hx v (u x)]
  dsimp [a, b]
  ring

/-- **Perfect fluid NEC (sufficient)**: if `0 ≤ ρ + p`, the perfect fluid satisfies NEC. -/
theorem perfectFluid_nec {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : 0 ≤ ρ x + p x) :
    g.SatisfiesNEC (g.perfectFluidStress ρ p u) x := by
  intro k hk
  rw [g.contract02_perfectFluidStress hx ρ p u k, hk, mul_zero, add_zero]
  exact mul_nonneg h (sq_nonneg _)

/-- **Perfect fluid NEC characterization**: when a null vector `k` with `g(u, k) ≠ 0` exists,
a perfect fluid satisfies NEC iff `0 ≤ ρ + p`. -/
theorem perfectFluid_nec_iff {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hnull : ∃ k : Fin n → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0) :
    g.SatisfiesNEC (g.perfectFluidStress ρ p u) x ↔ 0 ≤ ρ x + p x := by
  constructor
  · intro hnec
    rcases hnull with ⟨k, hk_null, hk_ne⟩
    have h := hnec k hk_null
    rw [g.contract02_perfectFluidStress hx ρ p u k, hk_null, mul_zero, add_zero] at h
    exact nonneg_of_mul_nonneg_left h (sq_pos_of_ne_zero hk_ne)
  · exact g.perfectFluid_nec hx

/-- **Perfect fluid WEC (sufficient)**: under reverse Cauchy–Schwarz,
`0 ≤ ρ ∧ 0 ≤ ρ + p` implies WEC. -/
theorem perfectFluid_wec {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (h : 0 ≤ ρ x ∧ 0 ≤ ρ x + p x) :
    g.SatisfiesWEC (g.perfectFluidStress ρ p u) x := by
  intro v hv
  rw [g.contract02_perfectFluidStress hx ρ p u v]
  have h1 : 0 ≤ (g.inner x (u x) v) ^ 2 + g.inner x v v := by
    have := hrcs.of_unitTimelike hu hv
    linarith
  have h2 : 0 ≤ -g.inner x v v := by
    unfold IsCausal at hv
    linarith
  have hid : (ρ x + p x) * (g.inner x (u x) v) ^ 2 + p x * g.inner x v v =
      (ρ x + p x) * ((g.inner x (u x) v) ^ 2 + g.inner x v v) + ρ x * (-g.inner x v v) := by
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg h.2 h1) (mul_nonneg h.1 h2)

/-- **Perfect fluid WEC characterization**: under reverse Cauchy–Schwarz and existence of a null
vector `k` with `g(u, k) ≠ 0`, a perfect fluid satisfies WEC iff `0 ≤ ρ ∧ 0 ≤ ρ + p`. -/
theorem perfectFluid_wec_iff {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (hnull : ∃ k : Fin n → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0) :
    g.SatisfiesWEC (g.perfectFluidStress ρ p u) x ↔ 0 ≤ ρ x ∧ 0 ≤ ρ x + p x := by
  constructor
  · intro hwec
    refine ⟨?_, (g.perfectFluid_nec_iff hx hnull).mp hwec.toNEC⟩
    have h := hwec (u x) hu.isCausal
    rw [g.contract02_perfectFluidStress hx ρ p u (u x), hu.inner_self] at h
    linarith
  · exact g.perfectFluid_wec hx hu hrcs

/-- **Perfect fluid SEC (sufficient, general dimension `n ≥ 3`)**: under reverse Cauchy–Schwarz,
`0 ≤ ρ + p ∧ 0 ≤ (n - 3) ρ + (n - 1) p` implies SEC. -/
theorem perfectFluid_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (h : 0 ≤ ρ x + p x ∧ 0 ≤ ((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x) :
    g.SatisfiesSEC (g.perfectFluidStress ρ p u) x := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
  intro v hv
  rw [g.contract02_perfectFluidStress hx ρ p u v, g.trace_perfectFluidStress hx hu]
  have h1 : 0 ≤ (g.inner x (u x) v) ^ 2 + g.inner x v v := by
    have := hrcs.of_unitTimelike hu hv.isCausal
    linarith
  have h2 : 0 ≤ -g.inner x v v := by
    unfold IsTimelike at hv
    linarith
  have hid :
      (ρ x + p x) * (g.inner x (u x) v) ^ 2 + p x * g.inner x v v -
        1 / ((n : ℝ) - 2) * (-ρ x + ((n : ℝ) - 1) * p x) * g.inner x v v =
      (ρ x + p x) * ((g.inner x (u x) v) ^ 2 + g.inner x v v) +
        ((((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x) / ((n : ℝ) - 2)) * (-g.inner x v v) := by
    field_simp [hn2_ne]
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg h.1 h1) (mul_nonneg (div_nonneg h.2 hn2.le) h2)

/-- **Perfect fluid SEC characterization (general dimension `n ≥ 3`)**: under reverse
Cauchy–Schwarz and existence of a null vector `k` with `g(u, k) ≠ 0`, a perfect fluid satisfies
SEC iff `0 ≤ ρ + p ∧ 0 ≤ (n - 3) ρ + (n - 1) p`. -/
theorem perfectFluid_sec_iff (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (hnull : ∃ k : Fin n → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0) :
    g.SatisfiesSEC (g.perfectFluidStress ρ p u) x ↔
      0 ≤ ρ x + p x ∧ 0 ≤ ((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2.ne'
  constructor
  · intro hsec
    have hC : 0 ≤ (((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x) / ((n : ℝ) - 2) := by
      have h0 := hsec (u x) hu.isTimelike
      rw [g.contract02_perfectFluidStress hx ρ p u (u x), g.trace_perfectFluidStress hx hu,
          hu.inner_self] at h0
      have hid :
          (ρ x + p x) * (-1) ^ 2 + p x * (-1) -
            1 / ((n : ℝ) - 2) * (-ρ x + ((n : ℝ) - 1) * p x) * (-1) =
          (((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x) / ((n : ℝ) - 2) := by
        field_simp [hn2_ne]
        ring
      linarith
    have h2 : 0 ≤ ((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x := by
      have := mul_nonneg hC hn2.le
      rwa [div_mul_cancel₀ _ hn2_ne] at this
    refine ⟨?_, h2⟩
    by_contra hlt
    push Not at hlt
    rcases hnull with ⟨k, hk_null, hk_ne⟩
    let C : ℝ := (((n : ℝ) - 3) * ρ x + ((n : ℝ) - 1) * p x) / ((n : ℝ) - 2)
    let M : ℝ := max 1 ((3 * C + 1) / (-(ρ x + p x)))
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let t : ℝ := -M / g.inner x (u x) k
    let v : Fin n → ℝ := fun μ => u x μ + t * k μ
    have htk : t * g.inner x (u x) k = -M := by
      dsimp [t]; field_simp [hk_ne]
    have hvv : g.inner x v v = -1 - 2 * M := by
      dsimp [v]
      rw [g.inner_add_left, g.inner_add_right, g.inner_add_right,
          g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right,
          hu.inner_self, hk_null, g.inner_symm hx k (u x)]
      linarith [htk]
    have huv : g.inner x (u x) v = -1 - M := by
      dsimp [v]
      rw [g.inner_add_right, g.inner_smul_right, hu.inner_self]
      linarith [htk]
    have hv_tl : g.IsTimelike x v := by
      unfold IsTimelike; linarith
    have hv_sec := hsec v hv_tl
    rw [g.contract02_perfectFluidStress hx ρ p u v, g.trace_perfectFluidStress hx hu,
        hvv, huv] at hv_sec
    have hid :
        (ρ x + p x) * (-1 - M) ^ 2 + p x * (-1 - 2 * M) -
          1 / ((n : ℝ) - 2) * (-ρ x + ((n : ℝ) - 1) * p x) * (-1 - 2 * M) =
        (ρ x + p x) * M ^ 2 + C * (1 + 2 * M) := by
      dsimp [C]
      field_simp [hn2_ne]
      ring
    rw [hid] at hv_sec
    have hM_bound : (3 * C + 1) / (-(ρ x + p x)) ≤ M := le_max_right _ _
    have hneg_pos : 0 < -(ρ x + p x) := by linarith
    have hmul : 3 * C + 1 ≤ (-(ρ x + p x)) * M := by
      have := mul_le_mul_of_nonneg_right hM_bound hneg_pos.le
      rw [div_mul_cancel₀ _ hneg_pos.ne'] at this
      linarith
    have h12M : 1 + 2 * M ≤ 3 * M := by linarith
    have hCM : C * (1 + 2 * M) ≤ (3 * C) * M := by nlinarith [hC, h12M]
    nlinarith [hv_sec, hmul, hCM, hM_pos]
  · exact g.perfectFluid_sec hn hx hu hrcs

/-- **Four-dimensional perfect fluid SEC (sufficient)**: under reverse Cauchy–Schwarz,
`0 ≤ ρ + p ∧ 0 ≤ ρ + 3 p` implies SEC. -/
theorem perfectFluid_sec_4d (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin 4 → ℝ) → ℝ} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (h : 0 ≤ ρ x + p x ∧ 0 ≤ ρ x + 3 * p x) :
    g.SatisfiesSEC (g.perfectFluidStress ρ p u) x := by
  refine g.perfectFluid_sec (by omega) hx hu hrcs ⟨h.1, ?_⟩
  norm_num
  linarith [h.2]

/-- **Four-dimensional perfect fluid SEC characterization**: under reverse Cauchy–Schwarz and
existence of a null vector `k` with `g(u, k) ≠ 0`, a perfect fluid in 4D satisfies SEC iff
`0 ≤ ρ + p ∧ 0 ≤ ρ + 3 p`. -/
theorem perfectFluid_sec_4d_iff (g : MetricField 4) {x : Fin 4 → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin 4 → ℝ) → ℝ} {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (hnull : ∃ k : Fin 4 → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0) :
    g.SatisfiesSEC (g.perfectFluidStress ρ p u) x ↔
      0 ≤ ρ x + p x ∧ 0 ≤ ρ x + 3 * p x := by
  rw [g.perfectFluid_sec_iff (by omega) hx hu hrcs hnull]
  constructor <;> (rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; norm_num at h2 ⊢; linarith)

/-- **Perfect fluid DEC (sufficient)**: under reverse Cauchy–Schwarz, `|p| ≤ ρ` implies DEC. -/
theorem perfectFluid_dec {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (h : |p x| ≤ ρ x) :
    g.SatisfiesDEC (g.perfectFluidStress ρ p u) x := by
  have hρ : 0 ≤ ρ x := le_trans (abs_nonneg _) h
  have hbounds := abs_le.mp h
  have hρp : 0 ≤ ρ x + p x := by linarith
  have hsq : p x ^ 2 ≤ ρ x ^ 2 := by
    calc
      p x ^ 2 = |p x| ^ 2 := (sq_abs _).symm
      _ ≤ ρ x ^ 2 := sq_le_sq' (by linarith [abs_nonneg (p x)]) h
  refine ⟨g.perfectFluid_wec hx hu hrcs ⟨hρ, hρp⟩, fun v hv => ?_⟩
  unfold IsCausal
  rw [g.inner_fluxVec_perfectFluidStress hx hu v]
  have h1 : (p x ^ 2 - ρ x ^ 2) * (g.inner x (u x) v) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have h2 : p x ^ 2 * g.inner x v v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv
  linarith

/-- **Perfect fluid DEC characterization**: under reverse Cauchy–Schwarz and existence of a null
vector `k` with `g(u, k) ≠ 0`, a perfect fluid satisfies DEC iff `|p| ≤ ρ`. -/
theorem perfectFluid_dec_iff {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {ρ p : (Fin n → ℝ) → ℝ} {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) (hrcs : g.ReverseCauchySchwarz x)
    (hnull : ∃ k : Fin n → ℝ, g.IsNull x k ∧ g.inner x (u x) k ≠ 0) :
    g.SatisfiesDEC (g.perfectFluidStress ρ p u) x ↔ |p x| ≤ ρ x := by
  constructor
  · intro hdec
    have hρ : 0 ≤ ρ x := ((g.perfectFluid_wec_iff hx hu hrcs hnull).mp hdec.toWEC).1
    rcases hnull with ⟨k, hk_null, hk_ne⟩
    have hflux := hdec.2 k hk_null.isCausal
    unfold IsCausal at hflux
    rw [g.inner_fluxVec_perfectFluidStress hx hu k, hk_null, mul_zero, add_zero] at hflux
    have hle : p x ^ 2 - ρ x ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left hflux (sq_pos_of_ne_zero hk_ne)
    have hsq : p x ^ 2 ≤ ρ x ^ 2 := by linarith
    have habs : |p x| ≤ |ρ x| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hρ] at habs
  · exact g.perfectFluid_dec hx hu hrcs

/-! ### 5. Minimally Coupled Scalar Field Energy Conditions -/

/-- Contraction of the minimally coupled scalar field stress-energy tensor with `v`:
`T_{μν} v^μ v^ν = (∑ μ, ∂_μ φ v^μ)² + g(v, v) L(φ)`. -/
theorem contract02_scalarFieldStress (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ)
    (x v : Fin n → ℝ) :
    contract02 (g.scalarFieldStress φ V) x v v =
      (∑ μ : Fin n, partialDeriv μ φ x * v μ) ^ 2 +
        g.inner x v v * g.scalarLagrangian φ V x := by
  unfold contract02 scalarFieldStress
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ μ : Fin n, ∑ ν : Fin n, partialDeriv μ φ x * partialDeriv ν φ x * v μ * v ν =
        (∑ μ : Fin n, partialDeriv μ φ x * v μ) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have h2 :
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * g.scalarLagrangian φ V x * v μ * v ν =
        g.inner x v v * g.scalarLagrangian φ V x := by
    unfold inner
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [h1, h2]

/-- **Scalar field NEC**: a minimally coupled scalar field ALWAYS satisfies NEC, regardless of the
potential `V` or the metric signature. -/
theorem scalarField_nec (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) :
    g.SatisfiesNEC (g.scalarFieldStress φ V) x := by
  intro k hk
  rw [g.contract02_scalarFieldStress φ V x k, hk, zero_mul, add_zero]
  exact sq_nonneg _

/-- Energy-momentum flux vector of a minimally coupled scalar field:
`-T^μ_α v^α = -(∑ α, ∂_α φ v^α) (∑ ν, g^{μν} ∂_ν φ) - L(φ) v^μ`. -/
theorem fluxVec_scalarFieldStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) (v : Fin n → ℝ) (μ : Fin n) :
    g.fluxVec (g.scalarFieldStress φ V) x v μ =
      -(∑ α : Fin n, partialDeriv α φ x * v α) *
          (∑ ν : Fin n, g.inv x μ ν * partialDeriv ν φ x) -
        g.scalarLagrangian φ V x * v μ := by
  unfold fluxVec scalarFieldStress
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  have h1 :
      ∑ ν : Fin n, ∑ α : Fin n,
          g.inv x μ ν * (partialDeriv ν φ x * partialDeriv α φ x) * v α =
        (∑ α : Fin n, partialDeriv α φ x * v α) *
          (∑ ν : Fin n, g.inv x μ ν * partialDeriv ν φ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => by ring
  have h2 :
      ∑ ν : Fin n, ∑ α : Fin n,
          g.inv x μ ν * (g.val x ν α * g.scalarLagrangian φ V x) * v α =
        g.scalarLagrangian φ V x * v μ := by
    rw [Finset.sum_comm]
    calc
      ∑ α : Fin n, ∑ ν : Fin n,
          g.inv x μ ν * (g.val x ν α * g.scalarLagrangian φ V x) * v α
        = ∑ α : Fin n, (∑ ν : Fin n, g.inv x μ ν * g.val x ν α) *
            (g.scalarLagrangian φ V x * v α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ α : Fin n, (if μ = α then (1 : ℝ) else 0) * (g.scalarLagrangian φ V x * v α) := by
          refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx μ α]
      _ = g.scalarLagrangian φ V x * v μ := by simp
  rw [h1, h2]
  ring

/-- Squared norm of the scalar field energy-momentum flux vector:
`g(J, J) = -2 V(φ) (∂_α φ v^α)² + L(φ)² g(v, v)`. -/
theorem inner_fluxVec_scalarFieldStress {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → ℝ) (v : Fin n → ℝ) :
    g.inner x (g.fluxVec (g.scalarFieldStress φ V) x v)
      (g.fluxVec (g.scalarFieldStress φ V) x v) =
      -2 * V (φ x) * (∑ α : Fin n, partialDeriv α φ x * v α) ^ 2 +
        (g.scalarLagrangian φ V x) ^ 2 * g.inner x v v := by
  let grad : Fin n → ℝ := fun μ => ∑ ν : Fin n, g.inv x μ ν * partialDeriv ν φ x
  let dφv : ℝ := ∑ α : Fin n, partialDeriv α φ x * v α
  let L : ℝ := g.scalarLagrangian φ V x
  have hgrad_any : ∀ w : Fin n → ℝ, g.inner x grad w = ∑ ν : Fin n, partialDeriv ν φ x * w ν := by
    intro w
    unfold inner
    calc
      ∑ μ : Fin n, ∑ ν : Fin n, g.val x μ ν * grad μ * w ν
        = ∑ ν : Fin n, (∑ α : Fin n,
            (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) * partialDeriv α φ x) * w ν := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul]
          calc
            ∑ μ : Fin n, g.val x μ ν * grad μ * w ν
              = ∑ μ : Fin n, ∑ α : Fin n,
                  g.inv x α μ * g.val x μ ν * partialDeriv α φ x * w ν := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                dsimp [grad]
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => by rw [g.inv_symm_apply hx μ α]; ring
            _ = ∑ α : Fin n, ∑ μ : Fin n,
                  g.inv x α μ * g.val x μ ν * partialDeriv α φ x * w ν := Finset.sum_comm
            _ = ∑ α : Fin n,
                  (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) * partialDeriv α φ x * w ν := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ ν : Fin n, partialDeriv ν φ x * w ν := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          congr 1
          calc
            ∑ α : Fin n, (∑ μ : Fin n, g.inv x α μ * g.val x μ ν) * partialDeriv α φ x
              = ∑ α : Fin n, (if α = ν then (1 : ℝ) else 0) * partialDeriv α φ x := by
                refine Finset.sum_congr rfl fun α _ => by rw [g.sum_inv_mul hx α ν]
            _ = partialDeriv ν φ x := by simp
  have hgrad_inner : g.inner x grad grad = g.gradSq φ x := by
    rw [hgrad_any grad]
    unfold gradSq
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp [grad]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have hgrad_v : g.inner x grad v = dφv := hgrad_any v
  have hJ : g.fluxVec (g.scalarFieldStress φ V) x v =
      fun μ => (-dφv) * grad μ + (-L) * v μ := by
    ext μ
    rw [g.fluxVec_scalarFieldStress hx φ V v μ]
    dsimp [grad, dφv, L]
    ring
  rw [hJ, g.inner_add_left, g.inner_add_right, g.inner_add_right,
      g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right,
      g.inner_smul_left, g.inner_smul_right, g.inner_smul_left, g.inner_smul_right,
      hgrad_inner, g.inner_symm hx v grad, hgrad_v]
  dsimp [L, scalarLagrangian]
  ring

/-- On any `MetricField n`, when `0 ≤ V (φ x)`, the scalar field energy-momentum flux vector
of every causal vector `v` is causal. -/
theorem scalarField_flux_isCausal_of_nonneg_potential {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {φ : (Fin n → ℝ) → ℝ} {V : ℝ → ℝ} (hV : 0 ≤ V (φ x)) {v : Fin n → ℝ}
    (hv : g.IsCausal x v) :
    g.IsCausal x (g.fluxVec (g.scalarFieldStress φ V) x v) := by
  unfold IsCausal
  rw [g.inner_fluxVec_scalarFieldStress hx φ V v]
  have h1 : -2 * V (φ x) * (∑ α : Fin n, partialDeriv α φ x * v α) ^ 2 ≤ 0 := by
    have : 0 ≤ 2 * V (φ x) * (∑ α : Fin n, partialDeriv α φ x * v α) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have h2 : (g.scalarLagrangian φ V x) ^ 2 * g.inner x v v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv
  linarith

end MetricField

/-- Purely algebraic kinetic nonnegativity lemma for scalar field WEC in an orthonormal frame:
if `0 ≤ sv ≤ v0²`, `0 ≤ sd`, and `p² ≤ sd * sv`, then
`0 ≤ (d0 * v0 + p)² + (1 / 2) * (v0² - sv) * (-d0² + sd)`. -/
private theorem scalarField_wec_kinetic_aux {d0 v0 sd sv p : ℝ}
    (hsd0 : 0 ≤ sd) (hsv0 : 0 ≤ sv) (hsv : sv ≤ v0 ^ 2) (hp : p ^ 2 ≤ sd * sv) :
    0 ≤ (d0 * v0 + p) ^ 2 + (1 / 2 : ℝ) * (v0 ^ 2 - sv) * (-d0 ^ 2 + sd) := by
  by_cases hcase : d0 ^ 2 ≤ sd
  · have h1 : 0 ≤ (d0 * v0 + p) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 / 2 : ℝ) * (v0 ^ 2 - sv) * (-d0 ^ 2 + sd) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · push Not at hcase
    let a : ℝ := |d0|
    let b : ℝ := Real.sqrt sd
    let c : ℝ := |v0|
    let d : ℝ := Real.sqrt sv
    have ha_ge_b : b ≤ a := by
      dsimp [a, b]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcase.le
    have hc_ge_d : d ≤ c := by
      dsimp [c, d]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsv
    have habs_p : |p| ≤ b * d := by
      dsimp [b, d]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hsd0]
      exact Real.sqrt_le_sqrt hp
    have hbd_le_ac : b * d ≤ a * c :=
      mul_le_mul ha_ge_b hc_ge_d (Real.sqrt_nonneg _) (abs_nonneg _)
    have htri : a * c - b * d ≤ |d0 * v0 + p| := by
      have h1 : |d0 * v0| - |p| ≤ |d0 * v0 + p| := by
        have hsub := abs_sub_abs_le_abs_sub (d0 * v0) (-p)
        simpa [sub_neg_eq_add, abs_neg] using hsub
      have h2 : |d0 * v0| = a * c := abs_mul d0 v0
      linarith
    have hsq : (a * c - b * d) ^ 2 ≤ (d0 * v0 + p) ^ 2 := by
      calc
        (a * c - b * d) ^ 2 ≤ |d0 * v0 + p| ^ 2 :=
          sq_le_sq' (by linarith) htri
        _ = (d0 * v0 + p) ^ 2 := sq_abs _
    have ha2 : a ^ 2 = d0 ^ 2 := sq_abs d0
    have hb2 : b ^ 2 = sd := Real.sq_sqrt hsd0
    have hc2 : c ^ 2 = v0 ^ 2 := sq_abs v0
    have hd2 : d ^ 2 = sv := Real.sq_sqrt hsv0
    have hnonneg : 0 ≤ (a * c - b * d) ^ 2 + (a * d - b * c) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [hsq, ha2, hb2, hc2, hd2, hnonneg]

namespace MetricField

/-- **Scalar field WEC**: on a Lorentzian spacetime admitting an orthonormal coframe
`e : OrthonormalCoframe m g (-1)`, if `0 ≤ V (φ x)` then the minimally coupled scalar field
satisfies WEC at `x ∈ g.domain`. -/
theorem scalarField_wec_of_nonneg_potential {m : ℕ} {g : MetricField (m + 1)}
    (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain)
    {φ : (Fin (m + 1) → ℝ) → ℝ} {V : ℝ → ℝ} (hV : 0 ≤ V (φ x)) :
    g.SatisfiesWEC (g.scalarFieldStress φ V) x := by
  intro v hv
  obtain ⟨D, hD⟩ : ∃ D : Fin (m + 1) → ℝ,
      ∀ a, D a = ∑ μ : Fin (m + 1), e.frame x μ a * partialDeriv μ φ x := ⟨_, fun _ => rfl⟩
  obtain ⟨Vf, hVf⟩ : ∃ Vf : Fin (m + 1) → ℝ,
      ∀ a, Vf a = ∑ μ : Fin (m + 1), e.coframe x a μ * v μ := ⟨_, fun _ => rfl⟩
  have hdφv : ∑ μ : Fin (m + 1), partialDeriv μ φ x * v μ =
      D 0 * Vf 0 + ∑ i : Fin m, D i.succ * Vf i.succ := by
    have hsum : ∑ μ : Fin (m + 1), partialDeriv μ φ x * v μ =
        ∑ a : Fin (m + 1), D a * Vf a := by
      calc
        ∑ μ : Fin (m + 1), partialDeriv μ φ x * v μ
          = ∑ μ : Fin (m + 1), partialDeriv μ φ x *
              ∑ ν : Fin (m + 1), (if μ = ν then (1 : ℝ) else 0) * v ν := by
            refine Finset.sum_congr rfl fun μ _ => by simp
        _ = ∑ μ : Fin (m + 1), partialDeriv μ φ x *
              ∑ ν : Fin (m + 1), (∑ a : Fin (m + 1), e.frame x μ a * e.coframe x a ν) * v ν := by
            refine Finset.sum_congr rfl fun μ _ => by
              congr 1
              refine Finset.sum_congr rfl fun ν _ => by rw [e.sum_frame_mul_coframe hx μ ν]
        _ = ∑ a : Fin (m + 1), D a * Vf a := by
            simp_rw [hD, hVf, Finset.sum_mul, Finset.mul_sum]
            conv_lhs =>
              arg 2; ext μ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hsum, Fin.sum_univ_succ]
  have hgradSq : g.gradSq φ x = -(D 0) ^ 2 + ∑ i : Fin m, (D i.succ) ^ 2 := by
    unfold gradSq
    have hstep :
        ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            g.inv x α β * partialDeriv α φ x * partialDeriv β φ x =
          ∑ a : Fin (m + 1), sigDiag m (-1) a * (D a) ^ 2 := by
      calc
        ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
            g.inv x α β * partialDeriv α φ x * partialDeriv β φ x
          = ∑ α : Fin (m + 1), ∑ β : Fin (m + 1), ∑ a : Fin (m + 1),
              sigDiag m (-1) a * (e.frame x α a * partialDeriv α φ x) *
                (e.frame x β a * partialDeriv β φ x) := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [e.inv_metric_eq hx α β, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin (m + 1), sigDiag m (-1) a * (D a) ^ 2 := by
            conv_lhs =>
              arg 2; ext α
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hD, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
    rw [hstep, Fin.sum_univ_succ]
    simp only [sigDiag_zero, sigDiag_succ, one_mul, neg_one_mul]
  have hvv : g.inner x v v = -(Vf 0) ^ 2 + ∑ i : Fin m, (Vf i.succ) ^ 2 := by
    rw [e.inner_eq_frame hx v v]
    simp_rw [← hVf, sq, neg_mul]
  have hsd0 : 0 ≤ ∑ i : Fin m, (D i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsv0 : 0 ≤ ∑ i : Fin m, (Vf i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsv : ∑ i : Fin m, (Vf i.succ) ^ 2 ≤ (Vf 0) ^ 2 := by
    unfold IsCausal at hv; linarith
  have hcs : (∑ i : Fin m, D i.succ * Vf i.succ) ^ 2 ≤
      (∑ i : Fin m, (D i.succ) ^ 2) * (∑ i : Fin m, (Vf i.succ) ^ 2) := by
    have hlag : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        (D i.succ * Vf j.succ - D j.succ * Vf i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp :
        ∑ i : Fin m, ∑ j : Fin m, (D i.succ * Vf j.succ - D j.succ * Vf i.succ) ^ 2 =
          2 * ((∑ i : Fin m, (D i.succ) ^ 2) * (∑ i : Fin m, (Vf i.succ) ^ 2) -
            (∑ i : Fin m, D i.succ * Vf i.succ) ^ 2) := by
      have hterm : ∀ i j : Fin m,
          (D i.succ * Vf j.succ - D j.succ * Vf i.succ) ^ 2 =
            (D i.succ) ^ 2 * (Vf j.succ) ^ 2 -
            2 * ((D i.succ * Vf i.succ) * (D j.succ * Vf j.succ)) +
            (D j.succ) ^ 2 * (Vf i.succ) ^ 2 := fun i j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin m, (D i.succ) ^ 2 * (Vf j.succ) ^ 2 =
          (∑ i : Fin m, (D i.succ) ^ 2) * (∑ j : Fin m, (Vf j.succ) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((D i.succ * Vf i.succ) * (D j.succ * Vf j.succ)) =
          2 * (∑ i : Fin m, D i.succ * Vf i.succ) ^ 2 := by
        rw [sq]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h3 : ∑ i : Fin m, ∑ j : Fin m, (D j.succ) ^ 2 * (Vf i.succ) ^ 2 =
          (∑ i : Fin m, (D i.succ) ^ 2) * (∑ j : Fin m, (Vf j.succ) ^ 2) := by
        rw [Finset.sum_comm]; exact h1
      rw [h1, h2, h3]; ring
    linarith
  have hkin := scalarField_wec_kinetic_aux (d0 := D 0) hsd0 hsv0 hsv hcs
  have hpot : 0 ≤ ((Vf 0) ^ 2 - ∑ i : Fin m, (Vf i.succ) ^ 2) * V (φ x) :=
    mul_nonneg (by linarith) hV
  rw [g.contract02_scalarFieldStress φ V x v, hdφv, hvv]
  unfold scalarLagrangian
  rw [hgradSq]
  have heq :
      (D 0 * Vf 0 + ∑ i : Fin m, D i.succ * Vf i.succ) ^ 2 +
        (-(Vf 0) ^ 2 + ∑ i : Fin m, (Vf i.succ) ^ 2) *
          (-(1 / 2 : ℝ) * (-(D 0) ^ 2 + ∑ i : Fin m, (D i.succ) ^ 2) - V (φ x)) =
      ((D 0 * Vf 0 + ∑ i : Fin m, D i.succ * Vf i.succ) ^ 2 +
        (1 / 2 : ℝ) * ((Vf 0) ^ 2 - ∑ i : Fin m, (Vf i.succ) ^ 2) *
          (-(D 0) ^ 2 + ∑ i : Fin m, (D i.succ) ^ 2)) +
      ((Vf 0) ^ 2 - ∑ i : Fin m, (Vf i.succ) ^ 2) * V (φ x) := by ring
  rw [heq]
  exact add_nonneg hkin hpot

/-- **Scalar field DEC**: on a Lorentzian spacetime admitting an orthonormal coframe
`e : OrthonormalCoframe m g (-1)`, if `0 ≤ V (φ x)` then the minimally coupled scalar field
satisfies DEC at `x ∈ g.domain`. -/
theorem scalarField_dec_of_nonneg_potential {m : ℕ} {g : MetricField (m + 1)}
    (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain)
    {φ : (Fin (m + 1) → ℝ) → ℝ} {V : ℝ → ℝ} (hV : 0 ≤ V (φ x)) :
    g.SatisfiesDEC (g.scalarFieldStress φ V) x :=
  ⟨g.scalarField_wec_of_nonneg_potential e hx hV,
    fun _ hv => g.scalarField_flux_isCausal_of_nonneg_potential hx hV hv⟩

/-! ### 6. Raychaudhuri Focusing Theorem from SEC -/

variable {n : ℕ} (g : MetricField n)

/-- Under the Einstein field equations `G_{μν} = κ² T_{μν}` in dimension `n ≥ 3`,
the Strong Energy Condition implies `R_{μν} v^μ v^ν ≥ 0` for every timelike vector `v`. -/
theorem ricci_contract_nonneg_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) {v : Fin n → ℝ} (hv : g.IsTimelike x v) :
    0 ≤ ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * v μ * v ν := by
  have hn2 : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hE0 : ∀ μ ν : Fin n, g.einstein μ ν x + 0 * g.val x μ ν = κ ^ 2 * T μ ν x := by
    intro μ ν; simpa using hE μ ν
  have hR := g.einstein_trace_identity hx hn2 hE0
  have hric : ∀ μ ν : Fin n,
      g.ricci μ ν x =
        κ ^ 2 * (T μ ν x - (1 / ((n : ℝ) - 2)) * g.traceTensor02 T x * g.val x μ ν) := by
    intro μ ν
    have hEμν := hE μ ν
    unfold einstein at hEμν
    rw [hR] at hEμν
    have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr hn2
    field_simp [hn2'] at hEμν ⊢
    linarith
  have hsum :
      ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * v μ * v ν =
        κ ^ 2 * (contract02 T x v v -
          (1 / ((n : ℝ) - 2)) * g.traceTensor02 T x * g.inner x v v) := by
    have hsplit : ∀ μ ν : Fin n,
        g.ricci μ ν x * v μ * v ν =
          κ ^ 2 * (T μ ν x * v μ * v ν) -
          (κ ^ 2 * ((1 / ((n : ℝ) - 2)) * g.traceTensor02 T x)) * (g.val x μ ν * v μ * v ν) := by
      intro μ ν; rw [hric μ ν]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold contract02 inner
    ring
  rw [hsum]
  exact mul_nonneg (sq_nonneg κ) (hsec v hv)

/-- Under the Einstein field equations `G_{μν} = κ² T_{μν}` in dimension `n ≥ 3`,
the Strong Energy Condition implies the timelike convergence condition `R_{μν} u^μ u^ν ≥ 0`
for every unit timelike vector `u`. -/
theorem ricci_u_u_nonneg_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : g.IsUnitTimelike u x) :
    0 ≤ ∑ μ : Fin n, ∑ ν : Fin n, g.ricci μ ν x * u x μ * u x ν :=
  g.ricci_contract_nonneg_of_sec hn hx hE hsec hu.isTimelike

/-- **Raychaudhuri focusing theorem from SEC**:
for a `C^2` irrotational (`ω = 0`) geodesic (`a = 0`) unit timelike congruence `u` on a `C^2`
metric `g` (`n ≥ 3`) with nonnegative shear squared (`0 ≤ σ²`) solving `G_{μν} = κ² T_{μν}` with
SEC at `x`, the expansion satisfies `u^μ ∂_μ θ ≤ -θ² / (n - 1)`. -/
theorem raychaudhuri_focusing_of_sec (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 2)
    {u : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ α : Fin n, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin n, g.congruenceAccel u α y = 0)
    (hirrot : ∀ α β : Fin n, g.congruenceVorticity u α β x = 0)
    (hσ : 0 ≤ g.congruenceShearSq u x)
    {κ : ℝ} {T : Fin n → Fin n → (Fin n → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin n, g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) :
    ∑ μ : Fin n, u x μ * partialDeriv μ (g.congruenceExpansion u) x ≤
      -(g.congruenceExpansion u x) ^ 2 / ((n : ℝ) - 1) := by
  have hray := g.general_raychaudhuri (by omega) hx hg hu hu_unit
  have hω : g.congruenceVorticitySq u x = 0 := by
    unfold congruenceVorticitySq
    exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
        rw [hirrot α β, mul_zero, zero_mul]
  have hdiv_a :
      ∑ μ : Fin n, g.covDerivVector (fun y a => g.congruenceAccel u a y) μ μ x = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    unfold covDerivVector
    have hpd : partialDeriv μ (fun y => g.congruenceAccel u μ y) x = 0 := by
      rw [partialDeriv_congr_on μ g.isOpen_domain hx fun y hy => hgeod y hy μ]
      simp
    have hsum : ∑ σ : Fin n, g.christoffel μ μ σ x * g.congruenceAccel u σ x = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hgeod x hx σ, mul_zero]
    rw [hpd, hsum, add_zero]
  have hric := g.ricci_u_u_nonneg_of_sec hn hx hE hsec (hu_unit x hx)
  rw [hray, hω, hdiv_a]
  linarith

end MetricField

/-- Purely algebraic lemma for nonnegativity of the squared norm of a symmetric spatial tensor:
for any symmetric `m × m` array `A` and vector `w : Fin m → ℝ` with `‖w‖² ≤ 1`,
`0 ≤ (wᵀ A w)² - 2 ‖A w‖² + ‖A‖_F²`. -/
private theorem spatial_symm_tensor_normSq_nonneg {m : ℕ}
    (A : Fin m → Fin m → ℝ) (hA : ∀ i j, A i j = A j i)
    (w : Fin m → ℝ) (hw : ∑ i : Fin m, (w i) ^ 2 ≤ 1) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j) ^ 2 -
      2 * (∑ i : Fin m, (∑ j : Fin m, A i j * w j) ^ 2) +
      ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  let r : ℝ := ∑ i : Fin m, (w i) ^ 2
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases hr : r = 0
  · have hw0 : ∀ i : Fin m, w i = 0 := by
      intro i
      have hsq : (w i) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => (w j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [sq_nonneg (w i)]
      exact sq_eq_zero_iff.mp hsq
    simp only [hw0, zero_mul, mul_zero, Finset.sum_const_zero, sq, sub_zero, zero_add]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let lam : ℝ := ∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j
    let Aw : Fin m → ℝ := fun i => ∑ j : Fin m, A i j * w j
    let v : Fin m → ℝ := fun i => Aw i - (lam / r) * w i
    let Aperp : Fin m → Fin m → ℝ :=
      fun i j => A i j - (lam / r ^ 2) * w i * w j - (1 / r) * (w i * v j + v i * w j)
    have hAw_w : ∑ i : Fin m, w i * Aw i = lam := by
      dsimp [Aw, lam]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hvw : ∑ i : Fin m, v i * w i = 0 := by
      dsimp [v]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin m, Aw i * w i = lam := by
        rw [← hAw_w]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : Fin m, (lam / r) * w i * w i = lam := by
        calc
          ∑ i : Fin m, (lam / r) * w i * w i
            = (lam / r) * r := by
              dsimp [r]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = lam := by field_simp [hr]
      linarith
    have hAw_sq : ∑ i : Fin m, (Aw i) ^ 2 = (∑ i : Fin m, (v i) ^ 2) + lam ^ 2 / r := by
      have hexp : ∑ i : Fin m, (v i) ^ 2 =
          (∑ i : Fin m, (Aw i) ^ 2) - 2 * (lam / r) * (∑ i : Fin m, w i * Aw i) +
            (lam / r) ^ 2 * r := by
        have hterm : ∀ i : Fin m,
            (v i) ^ 2 =
              (Aw i) ^ 2 - 2 * (lam / r) * (w i * Aw i) + (lam / r) ^ 2 * (w i) ^ 2 := by
          intro i; dsimp [v]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hexp, hAw_w]
      field_simp [hr]
      ring
    have hAv : ∑ i : Fin m, ∑ j : Fin m, A i j * w i * v j = ∑ i : Fin m, (v i) ^ 2 := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, A i j * w i * v j
          = ∑ j : Fin m, (∑ i : Fin m, A j i * w i) * v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [hA i j]
        _ = ∑ j : Fin m, (v j + (lam / r) * w j) * v j := by
            refine Finset.sum_congr rfl fun j _ => by dsimp [v, Aw]; ring
        _ = (∑ j : Fin m, (v j) ^ 2) + (lam / r) * (∑ j : Fin m, v j * w j) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin m, (v j) ^ 2 := by rw [hvw, mul_zero, add_zero]
    have hAperp_sq :
        ∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) -
            (2 / r) * (∑ i : Fin m, (v i) ^ 2) - lam ^ 2 / r ^ 2 := by
      have hterm : ∀ i j : Fin m,
          (Aperp i j) ^ 2 =
            (A i j) ^ 2 - 2 * (lam / r ^ 2) * (w i * A i j * w j) -
            2 * (1 / r) * (A i j * w i * v j) - 2 * (1 / r) * (A j i * w j * v i) +
            (lam / r ^ 2) ^ 2 * ((w i) ^ 2 * (w j) ^ 2) +
            2 * (lam / r ^ 2) * (1 / r) * ((w i) ^ 2 * (v j * w j) + (v i * w i) * (w j) ^ 2) +
            (1 / r) ^ 2 * ((w i) ^ 2 * (v j) ^ 2 + 2 * ((v i * w i) * (v j * w j)) +
              (v i) ^ 2 * (w j) ^ 2) := by
        intro i j
        dsimp [Aperp]
        rw [hA j i]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hpull : ∀ (c : ℝ) (f : Fin m → Fin m → ℝ),
          ∑ i : Fin m, ∑ j : Fin m, c * f i j = c * ∑ i : Fin m, ∑ j : Fin m, f i j := by
        intro c f
        simp_rw [← Finset.mul_sum]
      simp_rw [hpull]
      have hsum_Aji : ∑ i : Fin m, ∑ j : Fin m, A j i * w j * v i = ∑ i : Fin m, (v i) ^ 2 := by
        rw [Finset.sum_comm]; exact hAv
      have hww : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (w j) ^ 2 = r ^ 2 := by
        dsimp [r]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      have hwvw : ∑ i : Fin m, ∑ j : Fin m,
          ((w i) ^ 2 * (v j * w j) + (v i * w i) * (w j) ^ 2) = 0 := by
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (v j * w j) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.mul_sum, hvw, mul_zero]
        have h2 : ∑ i : Fin m, ∑ j : Fin m, (v i * w i) * (w j) ^ 2 = 0 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hvw, zero_mul]
        rw [h1, h2, add_zero]
      have hwv2 : ∑ i : Fin m, ∑ j : Fin m,
          ((w i) ^ 2 * (v j) ^ 2 + 2 * ((v i * w i) * (v j * w j)) + (v i) ^ 2 * (w j) ^ 2) =
          2 * r * ∑ i : Fin m, (v i) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have ha : ∑ i : Fin m, ∑ j : Fin m, (w i) ^ 2 * (v j) ^ 2 =
            r * ∑ j : Fin m, (v j) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        have hb : ∑ i : Fin m, ∑ j : Fin m, 2 * ((v i * w i) * (v j * w j)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, hvw, mul_zero, mul_zero]
        have hc : ∑ i : Fin m, ∑ j : Fin m, (v i) ^ 2 * (w j) ^ 2 =
            (∑ i : Fin m, (v i) ^ 2) * r := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
        rw [ha, hb, hc]; ring
      rw [hAv, hsum_Aji, hww, hwvw, hwv2]
      have hlam_eq : ∑ i : Fin m, ∑ j : Fin m, w i * A i j * w j = lam := rfl
      rw [hlam_eq]
      field_simp [hr]
      ring
    have hAperp_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hv_nonneg : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1r : 0 ≤ 1 - r := by linarith
    have hident :
        lam ^ 2 - 2 * (∑ i : Fin m, (Aw i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (Aperp i j) ^ 2) +
            (2 * (1 - r) / r) * (∑ i : Fin m, (v i) ^ 2) +
            ((1 - r) ^ 2 / r ^ 2) * lam ^ 2 := by
      rw [hAw_sq, hAperp_sq]
      field_simp [hr]
      ring
    change 0 ≤ lam ^ 2 - 2 * (∑ i : Fin m, (Aw i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2
    rw [hident]
    exact add_nonneg (add_nonneg hAperp_nonneg
      (mul_nonneg (div_nonneg (by linarith) hr_pos.le) hv_nonneg))
      (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

namespace MetricField

/-- On a Lorentzian spacetime admitting an orthonormal coframe `e : OrthonormalCoframe m g (-1)`,
the squared shear scalar `σ² = σ_{αβ} σ^{αβ}` of any `C^1` unit timelike congruence is
automatically nonnegative (`0 ≤ σ²`). -/
theorem congruenceShearSq_nonneg {m : ℕ} {g : MetricField (m + 1)}
    (e : OrthonormalCoframe m g (-1)) {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain)
    (hg : g.IsSmooth 1) {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y) :
    0 ≤ g.congruenceShearSq u x := by
  let S : Fin (m + 1) → Fin (m + 1) → ℝ := fun a b =>
    ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
      e.frame x α a * e.frame x β b * g.congruenceShear u α β x
  have hS_symm : ∀ a b : Fin (m + 1), S a b = S b a := by
    intro a b
    dsimp [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [g.congruenceShear_symm hx u β α]
    ring
  have hσ_eq : g.congruenceShearSq u x =
      (S 0 0) ^ 2 - 2 * (∑ i : Fin m, (S 0 i.succ) ^ 2) +
        ∑ i : Fin m, ∑ j : Fin m, (S i.succ j.succ) ^ 2 := by
    have hstep : g.congruenceShearSq u x =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
      unfold congruenceShearSq
      calc
        ∑ α : Fin (m + 1), ∑ β : Fin (m + 1), ∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
            g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x * g.congruenceShear u γ δ x
          = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b *
                (∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
                  e.frame x α a * e.frame x β b * g.congruenceShear u α β x) *
                (∑ γ : Fin (m + 1), ∑ δ : Fin (m + 1),
                  e.frame x γ a * e.frame x δ b * g.congruenceShear u γ δ x) := by
            have h1 : ∀ α β γ δ : Fin (m + 1),
                g.inv x α γ * g.inv x β δ * g.congruenceShear u α β x *
                  g.congruenceShear u γ δ x =
                ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
                  sigDiag m (-1) a * sigDiag m (-1) b *
                    (e.frame x α a * e.frame x β b * g.congruenceShear u α β x) *
                    (e.frame x γ a * e.frame x δ b * g.congruenceShear u γ δ x) := by
              intro α β γ δ
              rw [e.inv_metric_eq hx α γ, e.inv_metric_eq hx β δ,
                  Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h1]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β; arg 2; ext γ
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs =>
              arg 2; ext α; arg 2; ext β; arg 2; ext γ
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α; arg 2; ext β
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext α
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun δ _ => by ring
        _ = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
              sigDiag m (-1) a * sigDiag m (-1) b * (S a b) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
              dsimp [S]; ring
    rw [hstep, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, sigDiag_zero, sigDiag_succ, one_mul, neg_one_mul,
      neg_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsym : ∑ i : Fin m, (S i.succ 0) ^ 2 = ∑ i : Fin m, (S 0 i.succ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hS_symm i.succ 0]
    linarith
  let U : Fin (m + 1) → ℝ := fun a => ∑ μ : Fin (m + 1), e.coframe x a μ * u x μ
  have hU_unit : -(U 0) ^ 2 + ∑ i : Fin m, (U i.succ) ^ 2 = -1 := by
    have h := e.inner_eq_frame hx (u x) (u x)
    rw [(hu_unit x hx).inner_self] at h
    dsimp [U]
    simp only [sq]
    linarith
  have hU0_sq : 1 ≤ (U 0) ^ 2 := by
    have : 0 ≤ ∑ i : Fin m, (U i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hU0_ne : U 0 ≠ 0 := by
    intro h0; rw [h0] at hU0_sq; norm_num at hU0_sq
  have hUS : ∀ b : Fin (m + 1), ∑ a : Fin (m + 1), U a * S a b = 0 := by
    intro b
    calc
      ∑ a : Fin (m + 1), U a * S a b
        = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), (∑ μ : Fin (m + 1),
              (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * u x μ) *
                g.congruenceShear u α β x := by
          dsimp [U, S]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          -- Move `β` (pos 4) to pos 1: (a, μ, α, β) -> (β, a, μ, α)
          conv_lhs =>
            arg 2; ext a; arg 2; ext μ
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          -- Move `α` (pos 3) to pos 1: (a, μ, α) -> (α, a, μ)
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          -- Swap `(a, μ)` -> `(μ, a)`
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ β : Fin (m + 1), e.frame x β b *
            ∑ α : Fin (m + 1), u x α * g.congruenceShear u α β x := by
          refine Finset.sum_congr rfl fun β _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          congr 1
          calc
            ∑ μ : Fin (m + 1),
                (∑ a : Fin (m + 1), e.frame x α a * e.coframe x a μ) * u x μ
              = ∑ μ : Fin (m + 1), (if α = μ then (1 : ℝ) else 0) * u x μ := by
                refine Finset.sum_congr rfl fun μ _ => by rw [e.sum_frame_mul_coframe hx α μ]
            _ = u x α := by simp
      _ = 0 := by
          refine Finset.sum_eq_zero fun β _ => ?_
          rw [g.sum_u_mul_congruenceShear_eq_zero hx hg hu hu_unit β, mul_zero]
  let w : Fin m → ℝ := fun i => U i.succ / U 0
  have hw_le : ∑ i : Fin m, (w i) ^ 2 ≤ 1 := by
    have h1 : ∑ i : Fin m, (w i) ^ 2 = (∑ i : Fin m, (U i.succ) ^ 2) / (U 0) ^ 2 := by
      dsimp [w]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
    rw [h1, div_le_one (by positivity)]
    linarith
  have hS0j : ∀ j : Fin m, S 0 j.succ = -(∑ i : Fin m, S j.succ i.succ * w i) := by
    intro j
    have h0 := hUS j.succ
    rw [Fin.sum_univ_succ] at h0
    have hmul : U 0 * (S 0 j.succ + ∑ i : Fin m, S j.succ i.succ * w i) = 0 := by
      have hterm : U 0 * ∑ i : Fin m, S j.succ i.succ * w i =
          ∑ i : Fin m, U i.succ * S i.succ j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w]
        rw [hS_symm j.succ i.succ]
        field_simp [hU0_ne]
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hU0_ne
    linarith
  have hS00 : S 0 0 = ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j := by
    have h0 := hUS 0
    rw [Fin.sum_univ_succ] at h0
    have hstep : U 0 * S 0 0 = -(∑ j : Fin m, U j.succ * S 0 j.succ) := by
      have : ∑ j : Fin m, U j.succ * S j.succ 0 = ∑ j : Fin m, U j.succ * S 0 j.succ :=
        Finset.sum_congr rfl fun j _ => by rw [hS_symm j.succ 0]
      linarith
    have hmul : U 0 * (S 0 0 - ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j) = 0 := by
      have hterm : U 0 * ∑ i : Fin m, ∑ j : Fin m, w i * S i.succ j.succ * w j =
          -(∑ j : Fin m, U j.succ * S 0 j.succ) := by
        rw [Finset.mul_sum]
        calc
          ∑ i : Fin m, U 0 * ∑ j : Fin m, w i * S i.succ j.succ * w j
            = ∑ i : Fin m, U i.succ * ∑ j : Fin m, S i.succ j.succ * w j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [w]; field_simp [hU0_ne]
          _ = -(∑ i : Fin m, U i.succ * S 0 i.succ) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [hS0j i]; ring
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hU0_ne
    linarith
  rw [hσ_eq, hS00]
  have hS0_sq : ∑ i : Fin m, (S 0 i.succ) ^ 2 =
      ∑ i : Fin m, (∑ j : Fin m, S i.succ j.succ * w j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hS0j i, neg_sq]
  rw [hS0_sq]
  exact spatial_symm_tensor_normSq_nonneg (fun i j => S i.succ j.succ)
    (fun i j => hS_symm i.succ j.succ) w hw_le

/-- **Raychaudhuri focusing theorem on a Lorentzian orthonormal coframe**:
combines `raychaudhuri_focusing_of_sec` with `congruenceShearSq_nonneg`, requiring no external
`0 ≤ σ²` assumption. -/
theorem raychaudhuri_focusing_of_sec_orthonormal {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    {x : Fin (m + 1) → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 2)
    {u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (hu : ∀ α : Fin (m + 1), ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin (m + 1), g.congruenceAccel u α y = 0)
    (hirrot : ∀ α β : Fin (m + 1), g.congruenceVorticity u α β x = 0)
    {κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hE : ∀ μ ν : Fin (m + 1), g.einstein μ ν x = κ ^ 2 * T μ ν x)
    (hsec : g.SatisfiesSEC T x) :
    ∑ μ : Fin (m + 1), u x μ * partialDeriv μ (g.congruenceExpansion u) x ≤
      -(g.congruenceExpansion u x) ^ 2 / (((m + 1 : ℕ) : ℝ) - 1) :=
  g.raychaudhuri_focusing_of_sec (by omega) hx hg hu hu_unit hgeod hirrot
    (g.congruenceShearSq_nonneg e hx (fun a b => (hg a b).of_le (by norm_num))
      (fun α => (hu α).of_le (by norm_num)) hu_unit)
    hE hsec

end MetricField

end PseudoRiemannian
