import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Solutions.DeSitter
import PseudoRiemannian.Solutions.BianchiKasner
import PseudoRiemannian.Solutions.KantowskiSachs

/-!
# Cosmological Curvature Invariants as Functions of Cosmic Time

For spatially homogeneous cosmological spacetimes (FLRW, de Sitter, anti-de Sitter, Bianchi I,
Kasner, and Kantowski–Sachs), curvature scalars and diagonal Einstein tensor components depend
only on the cosmic time coordinate `t = x 0` (up to known metric or angular factors).

This module packages those 1-dimensional functions of `t : ℝ` together with:
1. **Domain existence lemmas**: showing that every valid cosmic time `t` lifts to a point
   `x ∈ g.domain` with `x 0 = t`.
2. **Bridge theorems**: identifying the 4D `MetricField 4` curvature quantities evaluated at any
   `x ∈ g.domain` with `x 0 = t` with the corresponding 1D function of `t`.

## Contents
* **FLRW** (`flrw a k ha`): `flrwRicciScalar`, `flrwEinstein00`, `flrwEinsteinSpatial`,
  `flrwKretschmann`, `flrw_exists_point_of_ne_zero`, and bridge theorems.
* **de Sitter** (`deSitter H`) and **anti-de Sitter** (`antiDeSitter L hL`):
  `deSitterRicciScalar`, `deSitterKretschmann`, `deSitter_exists_point`,
  `antiDeSitterRicciScalar`, `antiDeSitterKretschmann`, `antiDeSitter_exists_point`,
  and bridge theorems.
* **Bianchi I** (`bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃`): `bianchiIRicciScalar`, `bianchiIEinstein00`,
  `bianchiIEinstein11`, `bianchiIEinstein22`, `bianchiIEinstein33`, `bianchiIKretschmann`,
  `bianchiI_exists_point_of_ne_zero`, and bridge theorems.
* **Kasner** (`kasner p₁ p₂ p₃`): `kasnerRicciScalar`, `kasnerKretschmann`,
  `kasner_exists_point_of_pos`, and bridge theorems.
* **Kantowski–Sachs** (`kantowskiSachs a b ha hb`): `ksRicciScalar`, `ksEinstein00`,
  `ksEinstein11`, `ksEinsteinAngular`, `ksKretschmann`, `ks_exists_point_of_ne_zero`,
  and bridge theorems.

Note: Closed-form 4D Gauss–Bonnet densities `MetricField.gaussBonnetDensity` for these
cosmological solutions are proved separately in WP6 and are not duplicated here.
-/

namespace PseudoRiemannian

/-! ## FLRW spacetime -/

section FLRW

/-- The FLRW Ricci scalar curvature as a function of cosmic time `t`:
`R(t) = 6 (a''(t)/a(t) + a'(t)²/a(t)² + k/a(t)²)`. -/
noncomputable def flrwRicciScalar (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  6 * (deriv (deriv a) t / a t + deriv a t ^ 2 / a t ^ 2 + k / a t ^ 2)

/-- The FLRW time-time Einstein component `G_{00}` as a function of cosmic time `t`:
`G_{00}(t) = 3 (a'(t)² + k) / a(t)²`. -/
noncomputable def flrwEinstein00 (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  3 * (deriv a t ^ 2 + k) / a t ^ 2

/-- The FLRW spatial Einstein coefficient `G_{ii} / g_{ii}` (`i ∈ {1, 2, 3}`) as a function of
cosmic time `t`: `-(2 a''(t)/a(t) + (a'(t)² + k)/a(t)²)`. -/
noncomputable def flrwEinsteinSpatial (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  -(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2)

/-- The FLRW Kretschmann scalar as a function of cosmic time `t`:
`K(t) = 12 ((a''(t)/a(t))² + (a'(t)² + k)² / a(t)⁴)`. -/
noncomputable def flrwKretschmann (a : ℝ → ℝ) (k t : ℝ) : ℝ :=
  12 * ((deriv (deriv a) t / a t) ^ 2 + (deriv a t ^ 2 + k) ^ 2 / a t ^ 4)

/-- Whenever `a t ≠ 0`, there exists a point `x ∈ (flrw a k ha).domain` with `x 0 = t`. -/
theorem flrw_exists_point_of_ne_zero {a : ℝ → ℝ} {k t : ℝ} (ha : ContDiff ℝ 2 a)
    (ht : a t ≠ 0) :
    ∃ x ∈ (flrw a k ha).domain, x 0 = t := by
  let r : ℝ := 1 / (|k| + 2)
  refine ⟨![t, r, Real.pi / 2, 0], ?_, rfl⟩
  have hden : 0 < |k| + 2 := by linarith [abs_nonneg k]
  have hr : 0 < r := div_pos one_pos hden
  have hkr : 1 - k * r ^ 2 > 0 := by
    have hk_le : k ≤ |k| := le_abs_self k
    have hden_ge : 2 ≤ |k| + 2 := by linarith [abs_nonneg k]
    have hsq_gt : k < (|k| + 2) ^ 2 := by nlinarith
    have hmul : k * r ^ 2 < 1 := by
      have hden_sq : 0 < (|k| + 2) ^ 2 := sq_pos_of_pos hden
      have hrew : k * r ^ 2 = k / (|k| + 2) ^ 2 := by
        dsimp only [r]
        field_simp [ne_of_gt hden]
      rw [hrew, div_lt_one hden_sq]
      exact hsq_gt
    linarith
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  exact ⟨ht, hkr, hr, hsin⟩

/-- Bridge theorem: the FLRW Ricci scalar at `x ∈ (flrw a k ha).domain` with `x 0 = t` equals
`flrwRicciScalar a k t`. -/
theorem flrw_scalarCurvature_eq_timeFn {a : ℝ → ℝ} {k t : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrw a k ha).domain) (ht : x 0 = t) :
    (flrw a k ha).scalarCurvature x = flrwRicciScalar a k t := by
  rw [flrw_scalarCurvature hx, ht]
  rfl

/-- Bridge theorem: the FLRW Einstein `00` component at `x ∈ (flrw a k ha).domain` with `x 0 = t`
equals `flrwEinstein00 a k t`. -/
theorem flrw_einstein_00_eq_timeFn {a : ℝ → ℝ} {k t : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrw a k ha).domain) (ht : x 0 = t) :
    (flrw a k ha).einstein 0 0 x = flrwEinstein00 a k t := by
  rw [flrw_einstein_00 hx, ht]
  rfl

/-- Bridge theorem: for `i ≠ 0`, the FLRW spatial Einstein component `G_{ii}` at
`x ∈ (flrw a k ha).domain` with `x 0 = t` equals `flrwEinsteinSpatial a k t * g_{ii}(x)`. -/
theorem flrw_einstein_spatial_eq_timeFn {a : ℝ → ℝ} {k t : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrw a k ha).domain) (ht : x 0 = t) {i : Fin 4} (hi : i ≠ 0) :
    (flrw a k ha).einstein i i x = flrwEinsteinSpatial a k t * (flrw a k ha).val x i i := by
  rw [flrw_einstein_spatial hx hi, ht]
  rfl

/-- Bridge theorem: the FLRW Kretschmann scalar at `x ∈ (flrw a k ha).domain` with `x 0 = t`
equals `flrwKretschmann a k t`. -/
theorem flrw_kretschmann_eq_timeFn {a : ℝ → ℝ} {k t : ℝ} {ha : ContDiff ℝ 2 a}
    {x : Fin 4 → ℝ} (hx : x ∈ (flrw a k ha).domain) (ht : x 0 = t) :
    (flrw a k ha).kretschmann x = flrwKretschmann a k t := by
  rw [flrw_kretschmann hx, ht]
  rfl

end FLRW

/-! ## de Sitter and anti-de Sitter spacetimes -/

section DeSitter

/-- The de Sitter Ricci scalar curvature as a constant function of cosmic time `t`:
`R(t) = 12 H²`. -/
def deSitterRicciScalar (H _t : ℝ) : ℝ :=
  12 * H ^ 2

/-- The de Sitter Kretschmann scalar as a constant function of cosmic time `t`:
`K(t) = 24 H⁴`. -/
def deSitterKretschmann (H _t : ℝ) : ℝ :=
  24 * H ^ 4

/-- For every cosmic time `t`, there exists `x ∈ (deSitter H).domain` with `x 0 = t`. -/
theorem deSitter_exists_point (H t : ℝ) :
    ∃ x ∈ (deSitter H).domain, x 0 = t :=
  ⟨![t, 0, 0, 0], Set.mem_univ _, rfl⟩

/-- Bridge theorem: the de Sitter Ricci scalar at `x` with `x 0 = t` equals
`deSitterRicciScalar H t`. -/
theorem deSitter_scalarCurvature_eq_timeFn (H t : ℝ) {x : Fin 4 → ℝ}
    (_hx : x ∈ (deSitter H).domain) (_ht : x 0 = t) :
    (deSitter H).scalarCurvature x = deSitterRicciScalar H t :=
  deSitter_scalarCurvature H x

/-- Bridge theorem: the de Sitter Kretschmann scalar at `x` with `x 0 = t` equals
`deSitterKretschmann H t`. -/
theorem deSitter_kretschmann_eq_timeFn (H t : ℝ) {x : Fin 4 → ℝ}
    (_hx : x ∈ (deSitter H).domain) (_ht : x 0 = t) :
    (deSitter H).kretschmann x = deSitterKretschmann H t :=
  deSitter_kretschmann H x

/-- The anti-de Sitter Ricci scalar curvature as a constant function of coordinate time `t`:
`R(t) = -12 / L²`. -/
noncomputable def antiDeSitterRicciScalar (L _t : ℝ) : ℝ :=
  -12 / L ^ 2

/-- The anti-de Sitter Kretschmann scalar as a constant function of coordinate time `t`:
`K(t) = 24 / L⁴`. -/
noncomputable def antiDeSitterKretschmann (L _t : ℝ) : ℝ :=
  24 / L ^ 4

/-- For every coordinate time `t`, there exists `x ∈ (antiDeSitter L hL).domain` with `x 0 = t`. -/
theorem antiDeSitter_exists_point (L : ℝ) (hL : L ≠ 0) (t : ℝ) :
    ∃ x ∈ (antiDeSitter L hL).domain, x 0 = t :=
  ⟨![t, 0, 0, 1], by simp [antiDeSitterDomain], rfl⟩

/-- Bridge theorem: the anti-de Sitter Ricci scalar at `x ∈ (antiDeSitter L hL).domain` with
`x 0 = t` equals `antiDeSitterRicciScalar L t`. -/
theorem antiDeSitter_scalarCurvature_eq_timeFn (L : ℝ) (hL : L ≠ 0) (t : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ (antiDeSitter L hL).domain) (_ht : x 0 = t) :
    (antiDeSitter L hL).scalarCurvature x = antiDeSitterRicciScalar L t :=
  antiDeSitter_scalarCurvature L hL hx

/-- Bridge theorem: the anti-de Sitter Kretschmann scalar at `x ∈ (antiDeSitter L hL).domain`
with `x 0 = t` equals `antiDeSitterKretschmann L t`. -/
theorem antiDeSitter_kretschmann_eq_timeFn (L : ℝ) (hL : L ≠ 0) (t : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ (antiDeSitter L hL).domain) (_ht : x 0 = t) :
    (antiDeSitter L hL).kretschmann x = antiDeSitterKretschmann L t :=
  antiDeSitter_kretschmann L hL hx

end DeSitter

/-! ## Bianchi I and Kasner spacetimes -/

section BianchiKasner

/-- The Bianchi I Ricci scalar curvature as a function of cosmic time `t`:
`R(t) = 2 (a₁''/a₁ + a₂''/a₂ + a₃''/a₃ + H₁ H₂ + H₁ H₃ + H₂ H₃)`. -/
noncomputable def bianchiIRicciScalar (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (deriv (deriv a₁) t / a₁ t +
       deriv (deriv a₂) t / a₂ t +
       deriv (deriv a₃) t / a₃ t +
       (deriv a₁ t / a₁ t) * (deriv a₂ t / a₂ t) +
       (deriv a₁ t / a₁ t) * (deriv a₃ t / a₃ t) +
       (deriv a₂ t / a₂ t) * (deriv a₃ t / a₃ t))

/-- The Bianchi I Einstein `00` component as a function of cosmic time `t`:
`G_{00}(t) = H₁ H₂ + H₁ H₃ + H₂ H₃`. -/
noncomputable def bianchiIEinstein00 (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv a₁ t / a₁ t) * (deriv a₂ t / a₂ t) +
  (deriv a₁ t / a₁ t) * (deriv a₃ t / a₃ t) +
  (deriv a₂ t / a₂ t) * (deriv a₃ t / a₃ t)

/-- The Bianchi I Einstein `11` component as a function of cosmic time `t`:
`G_{11}(t) = -(a₂''/a₂ + a₃''/a₃ + H₂ H₃) a₁²`. -/
noncomputable def bianchiIEinstein11 (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv (deriv a₂) t / a₂ t +
    deriv (deriv a₃) t / a₃ t +
    (deriv a₂ t / a₂ t) * (deriv a₃ t / a₃ t)) * a₁ t ^ 2

/-- The Bianchi I Einstein `22` component as a function of cosmic time `t`:
`G_{22}(t) = -(a₁''/a₁ + a₃''/a₃ + H₁ H₃) a₂²`. -/
noncomputable def bianchiIEinstein22 (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv (deriv a₁) t / a₁ t +
    deriv (deriv a₃) t / a₃ t +
    (deriv a₁ t / a₁ t) * (deriv a₃ t / a₃ t)) * a₂ t ^ 2

/-- The Bianchi I Einstein `33` component as a function of cosmic time `t`:
`G_{33}(t) = -(a₁''/a₁ + a₂''/a₂ + H₁ H₂) a₃²`. -/
noncomputable def bianchiIEinstein33 (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(deriv (deriv a₁) t / a₁ t +
    deriv (deriv a₂) t / a₂ t +
    (deriv a₁ t / a₁ t) * (deriv a₂ t / a₂ t)) * a₃ t ^ 2

/-- The Bianchi I Kretschmann scalar as a function of cosmic time `t`:
`K(t) = 4 ((a₁''/a₁)² + (a₂''/a₂)² + (a₃''/a₃)² + (H₁ H₂)² + (H₁ H₃)² + (H₂ H₃)²)`. -/
noncomputable def bianchiIKretschmann (a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * ((deriv (deriv a₁) t / a₁ t) ^ 2 +
       (deriv (deriv a₂) t / a₂ t) ^ 2 +
       (deriv (deriv a₃) t / a₃ t) ^ 2 +
       ((deriv a₁ t / a₁ t) * (deriv a₂ t / a₂ t)) ^ 2 +
       ((deriv a₁ t / a₁ t) * (deriv a₃ t / a₃ t)) ^ 2 +
       ((deriv a₂ t / a₂ t) * (deriv a₃ t / a₃ t)) ^ 2)

/-- Whenever `a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0`, there exists
`x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain` with `x 0 = t`. -/
theorem bianchiI_exists_point_of_ne_zero {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    (ha₁ : ContDiff ℝ 2 a₁) (ha₂ : ContDiff ℝ 2 a₂) (ha₃ : ContDiff ℝ 2 a₃)
    (ht : a₁ t ≠ 0 ∧ a₂ t ≠ 0 ∧ a₃ t ≠ 0) :
    ∃ x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain, x 0 = t :=
  ⟨![t, 0, 0, 0], ht, rfl⟩

/-- Bridge theorem: the Bianchi I Ricci scalar at `x` with `x 0 = t` equals
`bianchiIRicciScalar a₁ a₂ a₃ t`. -/
theorem bianchiI_scalarCurvature_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).scalarCurvature x = bianchiIRicciScalar a₁ a₂ a₃ t := by
  rw [bianchiI_scalarCurvature hx, ht]
  rfl

/-- Bridge theorem: the Bianchi I Einstein `00` component at `x` with `x 0 = t` equals
`bianchiIEinstein00 a₁ a₂ a₃ t`. -/
theorem bianchiI_einstein_00_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 0 0 x = bianchiIEinstein00 a₁ a₂ a₃ t := by
  rw [bianchiI_einstein_00 hx, ht]
  rfl

/-- Bridge theorem: the Bianchi I Einstein `11` component at `x` with `x 0 = t` equals
`bianchiIEinstein11 a₁ a₂ a₃ t`. -/
theorem bianchiI_einstein_11_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 1 1 x = bianchiIEinstein11 a₁ a₂ a₃ t := by
  rw [bianchiI_einstein_11 hx, ht]
  rfl

/-- Bridge theorem: the Bianchi I Einstein `22` component at `x` with `x 0 = t` equals
`bianchiIEinstein22 a₁ a₂ a₃ t`. -/
theorem bianchiI_einstein_22_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 2 2 x = bianchiIEinstein22 a₁ a₂ a₃ t := by
  rw [bianchiI_einstein_22 hx, ht]
  rfl

/-- Bridge theorem: the Bianchi I Einstein `33` component at `x` with `x 0 = t` equals
`bianchiIEinstein33 a₁ a₂ a₃ t`. -/
theorem bianchiI_einstein_33_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).einstein 3 3 x = bianchiIEinstein33 a₁ a₂ a₃ t := by
  rw [bianchiI_einstein_33 hx, ht]
  rfl

/-- Bridge theorem: the Bianchi I Kretschmann scalar at `x` with `x 0 = t` equals
`bianchiIKretschmann a₁ a₂ a₃ t`. -/
theorem bianchiI_kretschmann_eq_timeFn {a₁ a₂ a₃ : ℝ → ℝ} {t : ℝ}
    {ha₁ : ContDiff ℝ 2 a₁} {ha₂ : ContDiff ℝ 2 a₂} {ha₃ : ContDiff ℝ 2 a₃}
    {x : Fin 4 → ℝ} (hx : x ∈ (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).domain) (ht : x 0 = t) :
    (bianchiI a₁ a₂ a₃ ha₁ ha₂ ha₃).kretschmann x = bianchiIKretschmann a₁ a₂ a₃ t := by
  rw [bianchiI_kretschmann hx, ht]
  rfl

/-- The Kasner Ricci scalar curvature as a function of cosmic time `t` (identically `0` under the
Kasner conditions). -/
def kasnerRicciScalar (_p₁ _p₂ _p₃ _t : ℝ) : ℝ :=
  0

/-- The Kasner Kretschmann scalar as a function of cosmic time `t`:
`K(t) = -16 p₁ p₂ p₃ / t⁴`. -/
noncomputable def kasnerKretschmann (p₁ p₂ p₃ t : ℝ) : ℝ :=
  -16 * p₁ * p₂ * p₃ / t ^ 4

/-- Whenever `0 < t`, there exists `x ∈ (kasner p₁ p₂ p₃).domain` with `x 0 = t`. -/
theorem kasner_exists_point_of_pos (p₁ p₂ p₃ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ x ∈ (kasner p₁ p₂ p₃).domain, x 0 = t :=
  ⟨![t, 0, 0, 0], ht, rfl⟩

/-- Bridge theorem: under the Kasner conditions, the Kasner Ricci scalar at `x` with `x 0 = t`
equals `kasnerRicciScalar p₁ p₂ p₃ t`. -/
theorem kasner_scalarCurvature_eq_timeFn {p₁ p₂ p₃ t : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ (kasner p₁ p₂ p₃).domain) (_ht : x 0 = t) :
    (kasner p₁ p₂ p₃).scalarCurvature x = kasnerRicciScalar p₁ p₂ p₃ t :=
  kasner_scalarCurvature_zero h1 h2 hx

/-- Bridge theorem: under the Kasner conditions, the Kasner Kretschmann scalar at `x` with
`x 0 = t` equals `kasnerKretschmann p₁ p₂ p₃ t`. -/
theorem kasner_kretschmann_eq_timeFn {p₁ p₂ p₃ t : ℝ}
    (h1 : p₁ + p₂ + p₃ = 1) (h2 : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1)
    {x : Fin 4 → ℝ} (hx : x ∈ (kasner p₁ p₂ p₃).domain) (ht : x 0 = t) :
    (kasner p₁ p₂ p₃).kretschmann x = kasnerKretschmann p₁ p₂ p₃ t := by
  rw [kasner_kretschmann h1 h2 hx, ht]
  rfl

end BianchiKasner

/-! ## Kantowski–Sachs spacetime -/

section KantowskiSachs

/-- The Kantowski–Sachs Ricci scalar curvature as a function of cosmic time `t`:
`R(t) = 2 a''/a + 4 b''/b + 4 a' b' / (a b) + 2 (1 + b'²) / b²`. -/
noncomputable def ksRicciScalar (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * deriv (deriv a) t / a t +
  4 * deriv (deriv b) t / b t +
  4 * deriv a t * deriv b t / (a t * b t) +
  2 * (1 + deriv b t ^ 2) / b t ^ 2

/-- The Kantowski–Sachs Einstein `00` component as a function of cosmic time `t`:
`G_{00}(t) = 2 a' b' / (a b) + (1 + b'²) / b²`. -/
noncomputable def ksEinstein00 (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * deriv a t * deriv b t / (a t * b t) + (1 + deriv b t ^ 2) / b t ^ 2

/-- The Kantowski–Sachs Einstein `11` component as a function of cosmic time `t`:
`G_{11}(t) = -a² (2 b'' / b + (1 + b'²) / b²)`. -/
noncomputable def ksEinstein11 (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  -a t ^ 2 * (2 * deriv (deriv b) t / b t + (1 + deriv b t ^ 2) / b t ^ 2)

/-- The Kantowski–Sachs angular Einstein factor (`G_{22}(t)` and `G_{33}(t) / sin² θ`) as a
function of cosmic time `t`: `-b² (a'' / a + b'' / b + a' b' / (a b))`. -/
noncomputable def ksEinsteinAngular (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  -b t ^ 2 *
    (deriv (deriv a) t / a t + deriv (deriv b) t / b t +
      deriv a t * deriv b t / (a t * b t))

/-- The Kantowski–Sachs Kretschmann scalar as a function of cosmic time `t`:
`K(t) = 4 ((a''/a)² + 2 (b''/b)² + 2 (a' b' / (a b))² + ((1 + b'²) / b²)²)`. -/
noncomputable def ksKretschmann (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * ((deriv (deriv a) t / a t) ^ 2 +
       2 * (deriv (deriv b) t / b t) ^ 2 +
       2 * (deriv a t * deriv b t / (a t * b t)) ^ 2 +
       ((1 + deriv b t ^ 2) / b t ^ 2) ^ 2)

/-- Whenever `a t ≠ 0 ∧ b t ≠ 0`, there exists `x ∈ (kantowskiSachs a b ha hb).domain` with
`x 0 = t`. -/
theorem ks_exists_point_of_ne_zero {a b : ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (ht : a t ≠ 0 ∧ b t ≠ 0) :
    ∃ x ∈ (kantowskiSachs a b ha hb).domain, x 0 = t := by
  refine ⟨![t, 0, Real.pi / 2, 0], ?_, rfl⟩
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  exact ⟨ht.1, ht.2, hsin⟩

/-- Bridge theorem: the Kantowski–Sachs Ricci scalar at `x` with `x 0 = t` equals
`ksRicciScalar a b t`. -/
theorem ks_scalarCurvature_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).scalarCurvature x = ksRicciScalar a b t := by
  rw [ks_scalarCurvature hx, ht]
  rfl

/-- Bridge theorem: the Kantowski–Sachs Einstein `00` component at `x` with `x 0 = t` equals
`ksEinstein00 a b t`. -/
theorem ks_einstein_00_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).einstein 0 0 x = ksEinstein00 a b t := by
  rw [ks_einstein_0_0 hx, ht]
  rfl

/-- Bridge theorem: the Kantowski–Sachs Einstein `11` component at `x` with `x 0 = t` equals
`ksEinstein11 a b t`. -/
theorem ks_einstein_11_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).einstein 1 1 x = ksEinstein11 a b t := by
  rw [ks_einstein_1_1 hx, ht]
  rfl

/-- Bridge theorem: the Kantowski–Sachs Einstein `22` component at `x` with `x 0 = t` equals
`ksEinsteinAngular a b t`. -/
theorem ks_einstein_22_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).einstein 2 2 x = ksEinsteinAngular a b t := by
  rw [ks_einstein_2_2 hx, ht]
  rfl

/-- Bridge theorem: the Kantowski–Sachs Einstein `33` component at `x` with `x 0 = t` equals
`ksEinsteinAngular a b t * Real.sin (x 2) ^ 2`. -/
theorem ks_einstein_33_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).einstein 3 3 x = ksEinsteinAngular a b t * Real.sin (x 2) ^ 2 := by
  rw [ks_einstein_3_3 hx, ht]
  rfl

/-- Bridge theorem: the Kantowski–Sachs Kretschmann scalar at `x` with `x 0 = t` equals
`ksKretschmann a b t`. -/
theorem ks_kretschmann_eq_timeFn {a b : ℝ → ℝ} {t : ℝ}
    {ha : ContDiff ℝ 2 a} {hb : ContDiff ℝ 2 b}
    {x : Fin 4 → ℝ} (hx : x ∈ (kantowskiSachs a b ha hb).domain) (ht : x 0 = t) :
    (kantowskiSachs a b ha hb).kretschmann x = ksKretschmann a b t := by
  rw [ks_kretschmann hx, ht]
  rfl

end KantowskiSachs

end PseudoRiemannian
