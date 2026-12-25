import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Green measure domination and radial moments of isotropic random walks

Lean companion to the manuscript by Andrea Motto. See `Green.sharp_threshold`,
`Green.green_domination`, and `Green.subcritical`. The geometric premise of the
intermediate reduction is proved in `Green.newton_shell`. The final namespace Manuscript gives the coordinate-space
statements, with real moments, explicit integrability, and both orders checked.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Green

/-! ## Convolution powers and renewal -/

section
/- Measures, convolution powers, and the unsigned version of (4).
   All measures are positive. No subtraction of infinite masses occurs. -/
section
variable {E : Type*} [MeasurableSpace E]
theorem split_dom {μ ν : Measure E} [SigmaFinite ν] (le : ν ≤ μ) :
    ∃ h : Measure E, μ = ν + h := by
  let s := disjointed (spanningSets ν)
  let h := fun n => μ.restrict (s n) - ν.restrict (s n)
  refine ⟨Measure.sum h, ?_⟩
  calc
    μ = Measure.sum (fun n => μ.restrict (s n)) :=
      (sum_restrict_disjointed_spanningSets μ ν).symm
    _ = Measure.sum (fun n => ν.restrict (s n)) + Measure.sum h := by
      rw [Measure.sum_add_sum]
      congr 1
      funext n
      haveI : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
        ⟨by simpa using measure_spanningSets_lt_top ν n⟩
      haveI : IsFiniteMeasure (ν.restrict (s n)) :=
        isFiniteMeasure_of_le (ν.restrict (spanningSets ν n))
          (Measure.restrict_mono (disjointed_subset _ _) le_rfl)
      exact (by rw [add_comm]; exact (Measure.sub_add_cancel_of_le
        (Measure.restrict_mono_measure le (s n))).symm)
    _ = _ := by rw [show Measure.sum (fun n => ν.restrict (s n)) = ν from
                     sum_restrict_disjointed_spanningSets ν ν]

theorem eq_prob {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (le : ν ≤ μ) : μ = ν := by
  obtain ⟨h, e⟩ := split_dom le
  have hu : 1 + h univ = (1 : ℝ≥0∞) + 0 := by
    calc
      _ = (ν + h) univ := by simp
      _ = μ univ := by rw [← e]
      _ = _ := by simp
  have eh := Measure.measure_univ_eq_zero.mp ((ENNReal.add_right_inj (by simp)).mp hu)
  simpa [eh] using e

variable [AddCommMonoid E] [MeasurableAdd₂ E]

def steps (J : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n+1 => J ∗ steps J n

instance stepFin (J : Measure E) [IsProbabilityMeasure J] (n : ℕ) :
    IsProbabilityMeasure (steps J n) := by
  induction n with
  | zero => simp only [steps]; infer_instance
  | succ n ih => rw [steps]; infer_instance

def visits (J : Measure E) := Measure.sum (steps J)

theorem renewal (J : Measure E) [IsProbabilityMeasure J] :
    visits J = Measure.dirac 0 + J ∗ visits J := by
  unfold visits Measure.conv
  rw [Measure.prod_sum_right, Measure.map_sum measurable_add.aemeasurable]
  ext s hs
  rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
      tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem balance (J K H : Measure E) [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    [SigmaFinite H] (hr : H = Measure.dirac 0 + J ∗ H) :
    H + (J ∗ K ∗ H) + K = Measure.dirac 0 + (J ∗ H) + K ∗ H := by
  have c : K ∗ H = K + J ∗ K ∗ H := by
    calc
      _ = K ∗ (Measure.dirac 0 + J ∗ H) := congrArg (fun m => K ∗ m) hr
      _ = _ := by rw [Measure.conv_add, Measure.conv_dirac_zero, ← Measure.conv_assoc,
                      Measure.conv_comm K J, Measure.conv_assoc]
  rw [← hr, add_assoc, add_comm (J ∗ K ∗ H), ← c]

theorem renewal_difference (J K H G h : Measure E)
    [IsProbabilityMeasure J] [IsProbabilityMeasure K] [SigmaFinite H] [SigmaFinite G]
    [SigmaFinite h] (r : H = Measure.dirac 0 + J ∗ H)
    (s : G = Measure.dirac 0 + K ∗ G) (e : H = G + h) :
    h + (J ∗ K ∗ h) + K = J + (J ∗ h) + K ∗ h := by
  have le : J ∗ K ∗ G ≤ H := by
    have c : J ∗ K ∗ G ≤ J ∗ G := by
      calc
        _ ≤ J ∗ (Measure.dirac 0 + K ∗ G) := by
          rw [Measure.conv_add]; exact Measure.le_add_left le_rfl
        _ = J ∗ G := congrArg (fun m => J ∗ m) s.symm
    refine c.trans ?_
    calc
      _ ≤ J ∗ (G + h) := by rw [Measure.conv_add]; exact Measure.le_add_right le_rfl
      _ = J ∗ H := by rw [← e]
      _ ≤ Measure.dirac 0 + J ∗ H := Measure.le_add_left le_rfl
      _ = H := r.symm
  haveI := Measure.sigmaFinite_of_le H le
  have s' := balance K J G s
  rw [← Measure.conv_assoc, Measure.conv_comm K J, Measure.conv_assoc] at s'
  have r' := balance J K H r
  rw [e, Measure.conv_add K G h, Measure.conv_add J G h, Measure.conv_add] at r'
  apply (Measure.add_right_inj G _ _).mp
  apply (Measure.add_right_inj (J ∗ K ∗ G) _ _).mp
  calc
    _ = (G + h) + ((J ∗ K ∗ G) + J ∗ K ∗ h) + K := by ac_rfl
    _ = _ := r'
    _ = (Measure.dirac 0 + (K ∗ G) + J ∗ G) + (J ∗ h) + K ∗ h := by ac_rfl
    _ = _ := by rw [← s']; ac_rfl
end

end

/-! ## Strict comparison by a common test function -/

section
section
variable {E : Type*} [MeasurableSpace E]

theorem zero_on {μ : Measure E} {w : E → ℝ≥0∞} (meas : Measurable w)
    (hz : ∫⁻ x, w x ∂μ = 0) {s : Set E} (pos : ∀ x ∈ s, 0 < w x) : μ s = 0 := by
  have h := (lintegral_eq_zero_iff meas).mp hz
  exact measure_mono_null (fun x hx => (pos x hx).ne') (ae_iff.mp h)

theorem local_to_global {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    {f : E → ℝ≥0∞} (mf : Measurable f) {b : ℝ≥0∞} (bf : b ≠ ⊤)
    (hm : ∫⁻ x, f x ∂J = ∫⁻ x, f x ∂K)
    (fin : (∫⁻ x, f x ∂J) ≠ ⊤)
    (inside : (∀ᵐ x ∂J, f x < b) ∨ (∀ᵐ x ∂K, f x < b))
    (loc : K.restrict {x | f x < b} ≤ J.restrict {x | f x < b}) :
    J = K := by
  let S := {x | f x < b}
  have ms : MeasurableSet S := measurableSet_lt mf measurable_const
  rcases inside with hj | hk
  · have js : J.restrict S = J := Measure.restrict_eq_self_of_ae_mem hj
    have le : K.restrict S ≤ J := loc.trans js.le
    obtain ⟨h, he⟩ := split_dom le
    let g := fun x => b - f x
    have mg : Measurable g := measurable_const.sub mf
    have gi : (∫⁻ x, g x ∂J) + (∫⁻ x, f x ∂J) = b := by
      rw [← lintegral_add_left mg]
      calc
        _ = ∫⁻ _x, b ∂J := lintegral_congr_ae (hj.mono fun _ hx => tsub_add_cancel_of_le hx.le)
        _ = _ := by simp
    have gk : b ≤ (∫⁻ x, g x ∂K) + (∫⁻ x, f x ∂K) := by
      rw [← lintegral_add_left mg]
      simpa using (lintegral_mono (μ := K) (f := fun _ => b)
        (g := fun x => g x + f x) (fun _ => le_tsub_add))
    have gs : (∫⁻ x, g x ∂K.restrict S) = ∫⁻ x, g x ∂K := by
      rw [← lintegral_indicator ms]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S
      · exact indicator_of_mem hx _
      · rw [indicator_of_not_mem hx, show g x = 0 from tsub_eq_zero_of_le (le_of_not_gt hx)]
    have ge : (∫⁻ x, g x ∂J) ≤ ∫⁻ x, g x ∂K := by
      apply ENNReal.le_of_add_le_add_right fin
      rw [gi,hm]
      exact gk
    have gh : ∫⁻ x, g x ∂h = 0 := by
      have gfin : (∫⁻ x, g x ∂K) ≠ ⊤ :=
        ne_top_of_le_ne_top bf (by simpa using
          (lintegral_mono (μ := K) (f := g) (g := fun _ => b) (fun _ => tsub_le_self)))
      rw [he,lintegral_add_measure,gs] at ge
      exact le_antisymm ((ENNReal.add_le_add_iff_left gfin).mp (by simpa using ge)) bot_le
    have hS : h S = 0 := zero_on mg gh (fun _ hx => tsub_pos_of_lt hx)
    have hev := congrArg (fun m : Measure E => m S) he
    simp only [Measure.add_apply, hS, add_zero, Measure.restrict_apply_self] at hev
    have hfull : K S = 1 := hev.symm.trans (by
      rw [← js, Measure.restrict_apply_self]
      simpa using (congrArg (fun m : Measure E => m univ) js))
    have hzero : K Sᶜ = 0 := by rw [measure_compl ms (measure_ne_top K S),hfull, measure_univ,tsub_self]
    have heq : K.restrict S = K := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hzero)
    exact eq_prob (heq.ge.trans le)
  · have eq : K.restrict S = K := Measure.restrict_eq_self_of_ae_mem hk
    exact eq_prob (eq.ge.trans (loc.trans Measure.restrict_le_self))
end

section
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]

theorem conv_null {J h : Measure E} [SFinite h] {s : Set E} (ms : MeasurableSet s)
    {w : E → ℝ≥0∞} (mw : Measurable w) (z : ∫⁻ x, w x ∂h = 0)
    (pos : ∀ᵐ x ∂J, ∀ y, x+y ∈ s → 0 < w y) : (J ∗ h) s = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add ms,
      Measure.prod_apply (measurable_add ms)]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [pos] with x hx
  exact zero_on mw z hx

/-- When the weight is not everywhere positive, the comparison only
requires positivity on the region swept out by the smaller ball and
one step in either walk. The cutoff is in moment coordinates. -/
def Covers (J K : Measure E) (f w : E → ℝ≥0∞) : Prop :=
  (∀ x, 0 < w x) ∨
  ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ((∀ᵐ x ∂J, f x < b) ∨ (∀ᵐ x ∂K, f x < b)) ∧
    (∀ x, f x < b → 0 < w x) ∧
    (∀ᵐ x ∂J, ∀ y, f (x+y) < b → 0 < w y) ∧
    (∀ᵐ x ∂K, ∀ y, f (x+y) < b → 0 < w y)

theorem weighted_strict {J K : Measure E}
    [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    [SigmaFinite (visits J)] [SigmaFinite (visits K)]
    (ne : J ≠ K) (dom : visits K ≤ visits J)
    {f w : E → ℝ≥0∞} (mf : Measurable f) (mw : Measurable w)
    (fin : (∫⁻ x, f x ∂J) ≠ ⊤)
    {c : ℝ≥0∞} (cp : c ≠ 0) (cf : c ≠ ⊤)
    (cov : Covers J K f w)
    (pairJ : (∫⁻ x, w x ∂visits J) = c * ∫⁻ x, f x ∂K)
    (pairK : (∫⁻ x, w x ∂visits K) = c * ∫⁻ x, f x ∂J) :
    (∫⁻ x, f x ∂J) < ∫⁻ x, f x ∂K := by
  obtain ⟨h, e⟩ := split_dom dom
  haveI := Measure.sigmaFinite_of_le (visits J)
    (show h ≤ visits J from (Measure.le_add_left (ν' := visits K) le_rfl).trans e.ge)
  rw [e, lintegral_add_measure, pairK] at pairJ
  apply (ENNReal.mul_lt_mul_left cp cf).mp
  apply lt_of_le_of_ne ((le_add_right le_rfl).trans pairJ.le)
  intro tied
  have hm : (∫⁻ x, f x ∂J) = ∫⁻ x, f x ∂K := le_antisymm
    ((ENNReal.mul_le_mul_left cp cf).mp tied.le) ((ENNReal.mul_le_mul_left cp cf).mp tied.ge)
  have z : ∫⁻ x, w x ∂h = 0 :=
    (ENNReal.add_right_inj (ENNReal.mul_ne_top cf fin)).mp (by rw [pairJ,tied,add_zero])
  have diff := renewal_difference J K _ _ h (renewal J) (renewal K) e
  apply ne
  rcases cov with all | ⟨b,bf,hit,ps,pj,pk⟩
  · have hz : h = 0 := Measure.measure_univ_eq_zero.mp (zero_on mw z fun x _ => all x)
    simpa [hz] using diff.symm
  · apply local_to_global mf bf hm fin hit
    let S := {x | f x < b}
    have ms : MeasurableSet S := measurableSet_lt mf measurable_const
    have jz : (J ∗ h) S = 0 := conv_null ms mw z pj
    have kz : (K ∗ h) S = 0 := conv_null ms mw z pk
    apply Measure.le_iff.mpr
    intro t mt
    rw [Measure.restrict_apply mt, Measure.restrict_apply mt]
    have eq := congrArg (fun m : Measure E => m (t ∩ S)) diff
    simp only [Measure.add_apply, measure_mono_null inter_subset_right jz,
      measure_mono_null inter_subset_right kz,add_zero] at eq
    exact (le_add_left le_rfl).trans eq.le
end

end

/-! ## Telescoping and Tonelli pairing -/

section
variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
def pot (m : Measure E) (a : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, a (y + x) ∂m

omit [MeasurableNeg E] in
theorem partial_identity {J : Measure E} [IsProbabilityMeasure J]
    {a N : E → ℝ≥0∞} (ma : Measurable a) (mn : Measurable N)
    (shell : ∀ x, a x + pot J N x = N x)
    (x : E) (n : ℕ) :
    (∑ i ∈ Finset.range n, pot (steps J i) a x) + pot (steps J n) N x = N x := by
  let u := fun n => pot (steps J n) a x
  let v := fun n => pot (steps J n) N x
  have shift (n : ℕ) : u n + v (n+1) = v n := by
    dsimp [u,v,pot]
    rw [steps, Measure.conv_comm, Measure.lintegral_conv (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
    apply lintegral_congr
    intro y
    simp only [add_right_comm y, add_comm y, add_assoc]
    simpa only [pot,add_comm,add_assoc,add_left_comm] using shell (y+x)
  have vzero : v 0 = N x := by
    dsimp [v,pot,steps]
    rw [lintegral_dirac' _ (by fun_prop),zero_add]
  have parts : ∀ n : ℕ, (∑ i ∈ Finset.range n, u i) + v n = N x := by
    intro n
    induction n with
    | zero => simpa using vzero
    | succ n ih => rw [Finset.sum_range_succ, add_assoc, shift, ih]
  exact parts n

omit [MeasurableNeg E] in
theorem potential_bound {J : Measure E} [IsProbabilityMeasure J]
    {a N : E → ℝ≥0∞} (ma : Measurable a) (mn : Measurable N)
    (shell : ∀ x, a x + pot J N x = N x) (x : E) :
    pot (visits J) a x ≤ N x := by
  unfold visits pot
  rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => (le_add_right le_rfl).trans (partial_identity ma mn shell x n).le

omit [MeasurableNeg E] in
theorem telescope {J : Measure E} [IsProbabilityMeasure J]
    {a N : E → ℝ≥0∞} (ma : Measurable a) (mn : Measurable N)
    (shell : ∀ x, a x + pot J N x = N x)
    (orig : a 0 = ⊤)
    (escape : ∀ x ≠ 0, Tendsto (fun n => pot (steps J n) N x) atTop (𝓝 0))
    (x : E) : pot (visits J) a x = N x := by
  let u := fun n => pot (steps J n) a x
  let v := fun n => pot (steps J n) N x
  have parts := partial_identity ma mn shell x
  unfold visits pot
  rw [lintegral_sum_measure]
  change ∑' n, u n = N x
  by_cases hx : x = 0
  · have hu : u 0 = ⊤ := by simp [u,pot,steps,hx,orig,lintegral_dirac' _ ma]
    have hn := shell 0
    rw [orig, top_add] at hn
    rw [hx, ← hn]
    exact top_unique (hu.symm.le.trans (ENNReal.le_tsum (f := u) 0))
  · have he := (ENNReal.tendsto_nat_tsum u).add (escape x hx)
    rw [add_zero] at he
    exact tendsto_nhds_unique he ((tendsto_const_nhds (x := N x)).congr (fun n => (parts n).symm))

def weight (m Q : Measure E) (a b : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ y, a (x + (z-y)) * b y ∂m ∂Q

variable {m Q : Measure E} [SFinite m] [SFinite Q] {a b N : E → ℝ≥0∞}

theorem weight_meas (ma : Measurable a) (mb : Measurable b) :
    Measurable (weight m Q a b) := by
  unfold weight
  fun_prop

omit [SFinite m] [SFinite Q] in
theorem weight_symm [m.IsAddLeftInvariant] [m.IsNegInvariant] :
    weight m Q a b = weight m Q b a := by
  funext x
  apply lintegral_congr
  intro z
  rw [← lintegral_sub_left_eq_self (fun y => a (x+(z-y))*b y) (x+z)]
  apply lintegral_congr
  intro y
  simp only [← add_sub_assoc, sub_sub_cancel,mul_comm]

theorem pairing {G : Measure E} [SFinite G]
    (ma : Measurable a) (mb : Measurable b) (mn : Measurable N)
    (ha : ∀ x, pot G a x = N x) :
    (∫⁻ x, weight m Q a b x ∂G) =
      ∫⁻ y, (∫⁻ z, N (z-y) ∂Q) * b y ∂m := by
  unfold weight
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc
    _ = ∫⁻ z, ∫⁻ y, N (z-y) * b y ∂m ∂Q := by
      apply lintegral_congr
      intro z
      rw [lintegral_lintegral_swap (by fun_prop)]
      apply lintegral_congr
      intro y
      rw [lintegral_mul_const _ (by fun_prop), ← ha]
      rfl
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      apply lintegral_congr
      intro y
      rw [lintegral_mul_const _ (by fun_prop)]

end

/-! ## Positivity and decay -/

section
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
  [BorelSpace E] [SecondCountableTopology E]
variable {m Q J K : Measure E} [SFinite m] [SFinite Q] [m.IsOpenPosMeasure]
  {a b : E → ℝ≥0∞}

/- A convolution is positive at the sum of two points of open positivity. -/
omit [SFinite Q] in
theorem weight_pos (ma : Measurable a) (mb : Measurable b)
    (oa : IsOpen {x | 0 < a x}) (ob : IsOpen {x | 0 < b x})
    {x z y : E} (ha : 0 < a (x+(z-y))) (hb : 0 < b y)
    (q : ∀ U : Set E, IsOpen U → z ∈ U → 0 < Q U) :
    0 < weight m Q a b x := by
  unfold weight
  rw [lintegral_pos_iff_support (by fun_prop)]
  have hU := oa.preimage (show Continuous (fun u => x + (u-y)) by fun_prop)
  apply lt_of_lt_of_le (q _ hU ha)
  apply measure_mono
  intro u hu
  apply ne_of_gt
  rw [lintegral_pos_iff_support (by fun_prop)]
  have hV := (oa.preimage (show Continuous (fun v => x+(u-v)) by fun_prop)).inter ob
  apply lt_of_lt_of_le (hV.measure_pos m ⟨y,hu,hb⟩)
  exact measure_mono (fun v hv => mul_ne_zero (ne_of_gt hv.1) (ne_of_gt hv.2))

theorem coverage (ma : Measurable a) (mb : Measurable b)
    (oa : IsOpen {x | 0 < a x}) (ob : IsOpen {x | 0 < b x})
    (az : 0 < a 0) (bz : 0 < b 0) (f : E → ℝ≥0∞)
    (hQ : Q.IsOpenPosMeasure ∨ (Q = Measure.dirac 0 ∧
      ((∀ x, 0 < a x) ∨ (∀ x, 0 < b x) ∨
       (∃ t : ℝ≥0∞, t ≠ ⊤ ∧
        ((∀ᵐ x ∂J, f x < t) ∨ (∀ᵐ x ∂K, f x < t)) ∧
        (∀ x, f x < t → 0 < a x ∧ 0 < b x) ∧
        (∀ᵐ x ∂J, 0 < a (-x)) ∧ (∀ᵐ x ∂K, 0 < b (-x)))))) :
    Covers J K f (weight m Q a b) := by
  rcases hQ with h | ⟨rfl,h⟩
  · left
    intro x
    apply weight_pos ma mb oa ob (z := -x) (y := 0) (by simpa using az) bz
    exact fun U ho hx => ho.measure_pos Q ⟨-x,hx⟩
  · have q : ∀ U : Set E, IsOpen U → (0:E) ∈ U → 0 < Measure.dirac (0:E) U := by
      intro U ho hu
      simp [Measure.dirac_apply' _ ho.measurableSet,hu]
    have wp := fun {x y : E} => weight_pos (m := m) (Q := Measure.dirac (0:E)) ma mb oa ob (x := x) (y := y) (z := 0)
    rcases h with h|h|⟨t,tf,hit,both,pj,pk⟩
    · exact Or.inl fun x => wp (h _) bz q
    · exact Or.inl fun x => wp (y := x) (by simpa using az) (h x) q
    right
    refine ⟨t,tf,hit,fun x hx => wp (by simpa using (both x hx).1) bz q,?_,?_⟩
    · filter_upwards [pj] with x hx
      intro y hy
      apply wp (y := x+y) _ (both _ hy).2 q
      simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hx
    · filter_upwards [pk] with x hx
      intro y hy
      apply wp _ hx q
      simpa [add_comm] using (both _ hy).1

omit [SecondCountableTopology E] in
/-- Local finiteness follows from the potential bound and a local lower bound. -/
theorem local_fin {G : Measure E} (ma : Measurable a)
    (fin : ∀ x ≠ 0, pot G a x < ⊤)
    (small : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∃ U : Set E, IsOpen U ∧ (0:E) ∈ U ∧
      (∃ y ∈ U, y ≠ (0:E)) ∧ ∀ y ∈ U, c ≤ a y) : IsLocallyFiniteMeasure G := by
  obtain ⟨c,hc,U,op,h0,⟨y,hy,ny⟩,hU⟩ := small
  constructor
  intro x
  obtain ⟨t,nt,ht⟩ : ∃ t : E, t ≠ 0 ∧ x+t ∈ U := by
    by_cases hx : x = 0
    · exact ⟨y,ny,by simpa [hx]⟩
    · exact ⟨-x,neg_ne_zero.mpr hx,by simpa⟩
  let A := {z | c ≤ a (z+t)}
  refine ⟨A, ?_, ?_⟩
  · exact Filter.mem_of_superset ((op.preimage (continuous_id.add continuous_const)).mem_nhds
      (show x+t ∈ U from ht)) (fun z hz => hU _ hz)
  · have lt : c * G A < ⊤ := lt_of_le_of_lt
      (mul_meas_ge_le_lintegral (show Measurable (fun z => a (z+t)) by fun_prop) c) (fin t nt)
    exact lt_top_iff_ne_top.mpr (fun h => lt.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hc,h⟩)))

/-- Once local finiteness is known, the walk escapes every compact,
without needing a separate characteristic-function convergence proof. -/
theorem drop_residual {J : Measure E} [IsProbabilityMeasure J]
    [IsLocallyFiniteMeasure (visits J)] {N : E → ℝ≥0∞}
    (tail : ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : Set E, IsCompact C ∧ ∀ y ∉ C, N y ≤ δ)
    {x : E} (fx : N x < ⊤)
    (cap : ∀ n, pot (steps J n) N x ≤ ∫⁻ y, min (N x) (N y) ∂steps J n) :
    Tendsto (fun n => pot (steps J n) N x) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨δ,hδ,hδε⟩ := exists_between he
  obtain ⟨C,hC,small⟩ := tail δ hδ
  have cm := hC.measurableSet
  have hh := hC.measure_lt_top (μ := visits J)
  unfold visits at hh
  rw [Measure.sum_apply _ cm] at hh
  have t0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hh.ne)
    (Or.inr fx.ne)
  have tδ := t0.add (tendsto_const_nhds (x := δ))
  rw [mul_zero,zero_add] at tδ
  filter_upwards [tδ.eventually (gt_mem_nhds hδε)] with n hn
  refine (cap n).trans (le_trans ?_ hn.le)
  calc
    _ ≤ ∫⁻ y, C.indicator (fun _ => N x) y + δ ∂steps J n := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : y ∈ C
      · rw [indicator_of_mem hy]
        exact (min_le_left _ _).trans (le_add_right le_rfl)
      · rw [indicator_of_not_mem hy,zero_add]
        exact (min_le_right _ _).trans (small y hy)
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator cm),lintegral_indicator_const cm]
      haveI := stepFin J n
      simp

end

/-! ## Power integrals and the Gaussian recurrence -/

section
def radial (d p R : ℝ) :=
  ∫ r in (0:ℝ)..R, r ^ (p - 1) - R ^ (2-d) * r ^ (d+p-3)

/-- The single-shell integral in (3), before multiplying by surface area. -/
theorem radial_eval {d p R : ℝ} (hd : 2 < d) (hp : 0 < p) (hr : 0 < R) :
    radial d p R = (d-2) / (p*(d+p-2)) * R ^ p := by
  have h1 : -1 < p-1 := by linarith
  have h2 : -1 < d+p-3 := by linarith
  unfold radial
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' h1)
    ((intervalIntegral.intervalIntegrable_rpow' h2).const_mul _),intervalIntegral.integral_const_mul,
    integral_rpow (.inl h1),integral_rpow (.inl h2)]
  rw [show p-1+1 = p by ring, show d+p-3+1 = d+p-2 by ring,
    Real.zero_rpow hp.ne', Real.zero_rpow (by linarith : d+p-2 ≠ 0),sub_zero,sub_zero,
    ← mul_div_assoc, ← Real.rpow_add hr, show 2-d+(d+p-2) = p by ring]
  have : 0 < d+p-2 := by linarith
  field_simp
  ring

/-- Unnormalized Gaussian moment on the positive half-line. -/
def gauss (β : ℝ) := ∫ x in Ioi (0:ℝ), x ^ (β-1) * Real.exp (-(1/2:ℝ)*x^(2:ℝ))
theorem gauss_eval {β : ℝ} (hb : 0 < β) :
    gauss β = (1/2:ℝ) ^ (-β/2) * (1/2) * Real.Gamma (β/2) := by
  unfold gauss
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  rw [show β-1+1 = β by ring]

theorem gauss_pos {β : ℝ} (hb : 0 < β) : 0 < gauss β := by
  rw [gauss_eval hb]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < β/2)
  positivity

theorem gauss_step {β : ℝ} (hb : 0 < β) : gauss (β+2) = β * gauss β := by
  rw [gauss_eval (by linarith : 0 < β+2), gauss_eval hb,
    show (β+2)/2 = β/2+1 by ring, Real.Gamma_add_one (by linarith),
    show -(β+2)/2 = -β/2+(-1) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<1/2),Real.rpow_neg_one]
  ring

def tilt (d β θ : ℝ) := ∫ x in Ioi (0:ℝ),
  x^(β-1)*Real.exp (-(1/2:ℝ)*x^(2:ℝ)) * (1-θ*x^2/d)

theorem tilt_eval {d β θ : ℝ} (hb : 0 < β) :
    tilt d β θ = (1-θ*β/d)*gauss β := by
  let g := fun t x : ℝ => x^(t-1)*Real.exp (-(1/2:ℝ)*x^(2:ℝ))
  have gi (t : ℝ) (ht : 0 < t) : IntegrableOn (g t) (Ioi 0) := by
    exact integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) (by norm_num)
  have e : tilt d β θ =
      ∫ x in Ioi (0:ℝ), g β x - (θ/d)*g (β+2) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have xp : 0 < x := hx
    dsimp only [g]
    rw [show β+2-1 = β-1+2 by ring, Real.rpow_add xp,Real.rpow_two]
    ring
  rw [e,integral_sub (gi β hb) ((gi (β+2) (by linarith)).const_mul _),integral_const_mul]
  change gauss β - (θ/d)*gauss (β+2) = _
  rw [gauss_step hb]
  ring

theorem choose_tail {d p : ℝ} (hd : p < d) (hs : d + p < 4) :
    ∃ α : ℝ, p < α ∧ α < min d 2 ∧ d < 2 * α - p := by
  obtain ⟨α,lo,hi⟩ := exists_between
    (show (d+p)/2 < min d 2 from lt_min (by linarith) (by linarith))
  exact ⟨α, by linarith, hi, by linarith⟩

theorem multiplier_identity {D t η : ℝ} (pos : 0 < D) (ok : 0 < 1 + t * D * η) :
    (D / (1 + t*D*η))⁻¹ = D⁻¹ + t*η ∧
    D / (1 + t*D*η) - D = -t * (D^2*η / (1 + t*D*η)) := by
  constructor <;> field_simp <;> ring

/-- The two endpoint limits and continuity are the analytic inputs. The
    choice of large scale is made BEFORE choosing a small perturbation.
    P encodes all other requirements on admissible perturbations. -/
theorem select_parameters {d β c : ℝ} (hd : 0 < d) (hb : d < β) (hc : 0 < c)
    (I : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → Prop)
    (lim : ∀ θ ∈ Icc (0:ℝ) 1, Tendsto (fun R => I R 0 θ) atTop (𝓝 (c * tilt d β θ)))
    (ct : ∀ R θ, θ ∈ Icc (0:ℝ) 1 → ContinuousAt (fun t => I R t θ) 0)
    (valid : ∀ R : ℝ, 0 < R → ∀ᶠ t in 𝓝[>] (0:ℝ), P R t ∧ ContinuousOn (I R t) (Icc 0 1)) :
    ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ P R t ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      ψ ∈ Ioo (0:ℝ) 1 ∧ I R t θ = 0 ∧ I R t ψ < 0 := by
  have bp := hd.trans hb
  have z : 0 < c * tilt d β 0 := by
    rw [tilt_eval bp,zero_mul,zero_div,sub_zero,one_mul]
    exact mul_pos hc (gauss_pos bp)
  have u : c * tilt d β 1 < 0 := by
    rw [tilt_eval bp,one_mul]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos
      (sub_neg.mpr ((one_lt_div hd).mpr hb)) (gauss_pos bp))
  have le : (0:ℝ) ≤ 1 := zero_le_one
  have a := (lim 0 (left_mem_Icc.mpr le)).eventually (lt_mem_nhds z)
  have b := (lim 1 (right_mem_Icc.mpr le)).eventually (gt_mem_nhds u)
  obtain ⟨R,rp,h0,h1⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.and b)).exists
  have t0 := ((ct R 0 (left_mem_Icc.mpr le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually (lt_mem_nhds h0)
  have t1 := ((ct R 1 (right_mem_Icc.mpr le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually (gt_mem_nhds h1)
  obtain ⟨t,⟨pt,con⟩,tp,lo,hi⟩ := ((valid R rp).and
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (t0.and t1))).exists
  obtain ⟨θ,inθ,e⟩ := intermediate_value_Ioo' le con (show (0:ℝ) ∈ Ioo _ _ from ⟨hi,lo⟩)
  obtain ⟨v,hv,neg⟩ := exists_between (show I R t 1 < 0 from hi)
  obtain ⟨ψ,inψ,ev⟩ := intermediate_value_Ioo' le con (show v ∈ Ioo _ _ from ⟨hv,neg.trans lo⟩)
  exact ⟨R,t,θ,ψ,rp,tp,pt,inθ,inψ,e,ev.trans_lt neg⟩

end

/-! ## Comparison from kernel identities -/

section
/- Moment integrand and intermediate hypotheses. Later sections construct
these data from NewtonShell and the step law hypotheses. -/
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
  [BorelSpace E] [SecondCountableTopology E]

def radiusPower (p : ℝ) (x : E) := ENNReal.ofReal (‖x‖ ^ p)
def moment (p : ℝ) (J : Measure E) := ∫⁻ x, radiusPower p x ∂J

structure ShellData (J : Measure E) (N a : E → ℝ≥0∞) : Prop where
  meas : Measurable a
  shell : ∀ x, a x + pot J N x = N x
  origin : a 0 = ⊤
  cap : ∀ x ≠ 0, ∀ n, pot (steps J n) N x ≤ ∫⁻ y, min (N x) (N y) ∂steps J n
  openPos : IsOpen {x | 0 < a x}
  lower : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∃ U : Set E, IsOpen U ∧ (0:E) ∈ U ∧
      (∃ y ∈ U, y ≠ (0:E)) ∧ ∀ y ∈ U, c ≤ a y

/-- k(x,y) is the single-shell defect at y from the step x.
The remaining polar-coordinate input concerns one radius at a time,
without any Green measures or comparison conclusion. -/
structure PolarData (m Q J : Measure E) (N a : E → ℝ≥0∞) (d p B : ℝ)
    (k : E → E → ℝ≥0∞) : Prop where
  measurableK : Measurable (Function.uncurry k)
  mix : ∀ y, a y = ∫⁻ x, k x y ∂J
  reduce : ∀ᵐ x ∂J, 0 < ‖x‖ ∧
    (∫⁻ y, (∫⁻ z, N (z-y) ∂Q) * k x y ∂m) =
      ENNReal.ofReal (B / (d-2) * radial d p ‖x‖)

variable {m Q J K : Measure E} [SFinite m] [SFinite Q]
    [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    {N a b : E → ℝ≥0∞} {d p B : ℝ} {k : E → E → ℝ≥0∞}

theorem polar_mass (mn : Measurable N)
    (hd : 2 < d) (hp : 0 < p) (hB : 0 < B)
    (D : PolarData m Q J N a d p B k) :
    (∫⁻ y, (∫⁻ z, N (z-y) ∂Q) * a y ∂m) =
      ENNReal.ofReal (B / (p * (d+p-2))) * moment p J := by
  have mk := D.measurableK
  have mk' (y : E) : Measurable (fun x => k x y) :=
    mk.comp (measurable_id.prodMk measurable_const)
  have hk : Measurable (fun t : E × E => k t.2 t.1) := mk.comp measurable_swap
  have mc : 0 < B / (p*(d+p-2)) := div_pos hB (mul_pos hp (by linarith))
  simp_rw [D.mix, ← lintegral_const_mul _ (mk' _)]
  rw [lintegral_lintegral_swap (by
    unfold Function.uncurry
    exact (Measurable.mul (show Measurable (fun u : E × E => ∫⁻ z, N (z-u.1) ∂Q) by fun_prop) hk).aemeasurable)]
  unfold moment
  rw [← lintegral_const_mul _ (by unfold radiusPower; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [D.reduce] with x hx
  rw [hx.2, radial_eval hd hp hx.1]
  unfold radiusPower
  rw [← ENNReal.ofReal_mul mc.le]
  congr 1
  have a' : 0 < d-2 := by linarith
  have b' : 0 < d+p-2 := by linarith
  field_simp
  ring

/-- The analytic comparison reduction. No assumption about the order
or equality of the single-step moments is hidden in the certificates. -/
theorem comparison [m.IsOpenPosMeasure] [m.IsAddLeftInvariant] [m.IsNegInvariant]
    (hd : 2 < d) (hp : 0 < p) (hB : 0 < B)
    (mn : Measurable N) (fn : ∀ x ≠ 0, N x < ⊤)
    (tail : ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : Set E, IsCompact C ∧ ∀ y ∉ C, N y ≤ δ)
    (j : ShellData J N a) (l : ShellData K N b)
    (pj : PolarData m Q J N a d p B k) (pk : PolarData m Q K N b d p B k)
    (hq : Q.IsOpenPosMeasure ∨ (Q = Measure.dirac 0 ∧
      ((∀ x, 0 < a x) ∨ (∀ x, 0 < b x) ∨
       (∃ t : ℝ≥0∞, t ≠ ⊤ ∧
        ((∀ᵐ x ∂J, radiusPower p x < t) ∨ (∀ᵐ x ∂K, radiusPower p x < t)) ∧
        (∀ x, radiusPower p x < t → 0 < a x ∧ 0 < b x) ∧
        (∀ᵐ x ∂J, 0 < a (-x)) ∧ (∀ᵐ x ∂K, 0 < b (-x))))))
    (ne : J ≠ K) (dom : visits K ≤ visits J) (fin : moment p J ≠ ⊤) :
    moment p J < moment p K := by
  haveI := local_fin (G := visits J) j.meas
    (fun x h => (potential_bound j.meas mn j.shell x).trans_lt (fn x h)) j.lower
  haveI := local_fin (G := visits K) l.meas
    (fun x h => (potential_bound l.meas mn l.shell x).trans_lt (fn x h)) l.lower
  have hj := telescope j.meas mn j.shell j.origin
    (fun x h => drop_residual tail (fn x h) (j.cap x h))
  have hl := telescope l.meas mn l.shell l.origin
    (fun x h => drop_residual tail (fn x h) (l.cap x h))
  have wp := coverage (m := m) j.meas l.meas j.openPos l.openPos
    (by rw [j.origin]; simp) (by rw [l.origin]; simp) (radiusPower p) hq
  have cpos : 0 < ENNReal.ofReal (B / (p*(d+p-2))) :=
    ENNReal.ofReal_pos.mpr (div_pos hB (mul_pos hp (by linarith)))
  apply weighted_strict ne dom (by unfold radiusPower; fun_prop)
    (weight_meas j.meas l.meas) fin cpos.ne' ENNReal.ofReal_ne_top wp
  · exact (pairing j.meas l.meas mn hj).trans (polar_mass mn hd hp hB pk)
  · rw [weight_symm]
    exact (pairing l.meas j.meas mn hl).trans (polar_mass mn hd hp hB pj)

end

/-! ## Radial profiles and derivatives -/

section
/-- The derivative part of the crossing assertion, without any hypotheses
    on measures. It is enough that the difference is differentiable. -/
theorem derivative_exchange {f : ℝ → ℝ}
    (df : DifferentiableOn ℝ f (Ioi 0))
    (dc : ContinuousOn (deriv f) (Ioi 0))
    (lim : Tendsto f atTop (𝓝 0))
    (pos : ∃ x > 0, 0 < f x) (neg : ∃ y > 0, f y < 0) :
    (∃ x > 0, deriv f x < 0) ∧ (∃ y > 0, 0 < deriv f y) ∧
    (∃ z > 0, deriv f z = 0) := by
  classical
  obtain ⟨x,hx,xp⟩ := pos
  obtain ⟨y,hy,yn⟩ := neg
  have hn : ∃ u > 0, deriv f u < 0 := by
    by_contra! hu
    have mon := monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ)) df.continuousOn
      (df.mono interior_subset) (fun a ha => hu a (interior_subset ha))
    obtain ⟨v,xv,fv⟩ := ((eventually_ge_atTop x).and (lim.eventually (gt_mem_nhds xp))).exists
    exact not_le.mpr fv (mon hx (hx.trans_le xv) xv)
  have hp : ∃ u > 0, 0 < deriv f u := by
    by_contra! hu
    have mon := antitoneOn_of_deriv_nonpos (convex_Ioi (0:ℝ)) df.continuousOn
      (df.mono interior_subset) (fun a ha => hu a (interior_subset ha))
    obtain ⟨v,yv,fv⟩ := ((eventually_ge_atTop y).and (lim.eventually (lt_mem_nhds yn))).exists
    exact not_le.mpr fv (mon hy (hy.trans_le yv) yv)
  refine ⟨hn,hp,?_⟩
  obtain ⟨u,hu,un⟩ := hn
  obtain ⟨v,hv,vp⟩ := hp
  exact isPreconnected_Ioi.intermediate_value (show u ∈ Ioi (0:ℝ) from hu)
    (show v ∈ Ioi (0:ℝ) from hv) dc ⟨un.le,vp.le⟩

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

def Profile (m H : Measure E) (g : ℝ → ℝ) : Prop :=
  ∀ S : Set E, MeasurableSet S → H S = Measure.dirac (0:E) S +
    ∫⁻ x in S, ENNReal.ofReal (g ‖x‖) ∂m

theorem profile_witness {m H G : Measure E} [NoAtoms m] [MeasurableSingletonClass E]
    {f g : ℝ → ℝ} (hf : Profile m H f) (hg : Profile m G g)
    (hne : ¬H ≤ G) : ∃ x > 0, g x < f x := by
  by_contra! h
  apply hne
  apply Measure.le_iff.mpr
  intro s ms
  rw [hf s ms,hg s ms]
  apply add_le_add le_rfl
  apply lintegral_mono_ae
  apply ae_restrict_of_ae
  filter_upwards [show ∀ᵐ x ∂m, x ≠ (0:E) from ae_iff.mpr (by simp)] with x hx
  exact ENNReal.ofReal_le_ofReal (h _ (norm_pos_iff.mpr hx))

theorem force_exchange {m H G : Measure E} [NoAtoms m] [MeasurableSingletonClass E]
    {f g : ℝ → ℝ} (hf : Profile m H f) (hg : Profile m G g)
    (h1 : ¬H ≤ G) (h2 : ¬G ≤ H)
    (df : ∀ x > 0, DifferentiableAt ℝ f x) (dg : ∀ x > 0, DifferentiableAt ℝ g x)
    (dc : ContinuousOn (deriv (f-g)) (Ioi 0))
    (lim : Tendsto (f-g) atTop (𝓝 0)) :
    (∃ x > 0, -deriv g x < -deriv f x) ∧
    (∃ x > 0, -deriv f x < -deriv g x) ∧
    (∃ x > 0, -deriv f x = -deriv g x) := by
  obtain ⟨x,hx,xp⟩ := profile_witness hf hg h1
  obtain ⟨y,hy,yn⟩ := profile_witness hg hf h2
  have d : DifferentiableOn ℝ (f-g) (Ioi 0) :=
    fun z hz => ((df z hz).sub (dg z hz)).differentiableWithinAt
  obtain ⟨⟨u,hu,un⟩,⟨v,hv,vp⟩,⟨w,hw,we⟩⟩ :=
    derivative_exchange d dc lim ⟨x,hx,sub_pos.mpr xp⟩ ⟨y,hy,sub_neg.mpr yn⟩
  change deriv (fun x => f x - g x) u < 0 at un
  change 0 < deriv (fun x => f x - g x) v at vp
  change deriv (fun x => f x - g x) w = 0 at we
  rw [deriv_sub (df _ hu) (dg _ hu)] at un
  rw [deriv_sub (df _ hv) (dg _ hv)] at vp
  rw [deriv_sub (df _ hw) (dg _ hw)] at we
  exact ⟨⟨u,hu,neg_lt_neg (sub_neg.mp un)⟩,⟨v,hv,neg_lt_neg (sub_pos.mp vp)⟩,
    ⟨w,hw,congrArg Neg.neg (sub_eq_zero.mp we)⟩⟩

end

/-! ## Limits and the subcritical parameter range -/

section
/-- DCT in Section 5. Here L(k) is D(k)/k^α and g is the tilted
Gaussian integrand. -/
def gaussFn (β u : ℝ) := u^(β-1)*Real.exp (-(1/2:ℝ)*u^(2:ℝ))
def tiltFn (d β θ u : ℝ) := gaussFn β u * (1-θ*u^2/d)

theorem tilt_integrable {β : ℝ} (hb : 0 < β) (d θ : ℝ) :
    IntegrableOn (tiltFn d β θ) (Ioi 0) := by
  have hi (v : ℝ) (hv : 0 < v) : IntegrableOn (gaussFn v) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) (by norm_num)
  apply ((hi β hb).sub ((hi (β+2) (by linarith)).const_mul (θ/d))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have xp : 0 < x := hx
  dsimp [tiltFn,gaussFn]
  rw [show β+2-1 = β-1+2 by ring, Real.rpow_add xp,Real.rpow_two]
  ring

theorem scaled_limit {L : ℝ → ℝ} {c β : ℝ}
    (ml : Measurable L) (bound : ∀ k > 0, |L k| ≤ c)
    (asymp : Tendsto L (𝓝[>] 0) (𝓝 c)) (hb : 0 < β) (d θ : ℝ) :
    Tendsto (fun R : ℝ => ∫ u in Ioi (0:ℝ), (L (u/R))^2 * tiltFn d β θ u)
        atTop (𝓝 (c^2 * tilt d β θ)) := by
  change Tendsto _ _ (𝓝 (c^2 * ∫ u in Ioi (0:ℝ), tiltFn d β θ u))
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => c^2 * ‖tiltFn d β θ u‖)
  · exact Eventually.of_forall fun R => Measurable.aestronglyMeasurable (by
      unfold tiltFn gaussFn; fun_prop)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (bound _ (div_pos hu hr)) 2) (norm_nonneg _)
  · exact (tilt_integrable hb d θ).norm.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h : Tendsto (fun R : ℝ => u/R) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨
        (tendsto_const_nhds.div_atTop tendsto_id),
        ((eventually_gt_atTop (0:ℝ)).mono fun R hr => div_pos hu hr)⟩
    exact ((asymp.comp h).pow 2).mul tendsto_const_nhds

/-- The change of sign uses both order inequalities d+p<4 and p<d.
It is impossible to satisfy the parameter requirements above threshold. -/
theorem threshold_exact {d p : ℝ} (hpd : p < d) :
    (∃ α : ℝ, p < α ∧ α < min d 2 ∧ d < 2*α-p) ↔ d+p < 4 := by
  constructor
  · rintro ⟨α,_,a,h⟩
    have := lt_of_lt_of_le a (min_le_right _ _)
    linarith
  · exact choose_tail hpd

/-- Selection of two interior tilt parameters under the stated analytic inputs. -/
theorem subcritical_reduction {d p α c : ℝ} (hd : 0 < d)
    (ht : d < 2*α-p) (hc : 0 < c)
    {L : ℝ → ℝ} (ml : Measurable L) (bound : ∀ k > 0, |L k| ≤ c)
    (asymp : Tendsto L (𝓝[>] 0) (𝓝 c))
    (I : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → Prop)
    (atZero : ∀ R θ, 0 < R → I R 0 θ =
      ∫ u in Ioi (0:ℝ), (L (u/R))^2 * tiltFn d (2*α-p) θ u)
    (ct : ∀ R θ, θ ∈ Icc (0:ℝ) 1 → ContinuousAt (fun t => I R t θ) 0)
    (valid : ∀ R : ℝ, 0 < R → ∀ᶠ t in 𝓝[>] (0:ℝ), P R t ∧ ContinuousOn (I R t) (Icc 0 1)) :
    ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ P R t ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      ψ ∈ Ioo (0:ℝ) 1 ∧ I R t θ = 0 ∧ I R t ψ < 0 := by
  apply select_parameters hd ht (pow_pos hc 2) I P _ ct valid
  intro θ _
  apply (scaled_limit ml bound asymp (hd.trans ht) d θ).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  exact (atZero R θ hr).symm

end

/-! ## Polar integration -/

section
/-- Euclidean polar integration. The Newtonian kernel here has no
normalizing prefactor. A positive scalar cancels from the comparison. -/
def shellProfile (d p R r : ℝ) :=
  if r ≤ R then r^(p-2)*(r^(2-d)-R^(2-d)) else 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]
    {d p R : ℝ}

def area (m : Measure E) : ℝ :=
  (Module.finrank ℝ E : ℝ) * m.real (Metric.ball 0 1)

theorem polar_eval (dim : (Module.finrank ℝ E : ℝ) = d)
    (hd : 2 < d) (hr : 0 < R) (p : ℝ) :
    (∫ x, shellProfile d p R ‖x‖ ∂m) = area m * radial d p R := by
  rw [integral_fun_norm_addHaar]
  simp only [smul_eq_mul,nsmul_eq_mul,area,mul_assoc]
  congr 1
  congr 1
  have natle : 1 ≤ Module.finrank ℝ E := by
    exact_mod_cast (show (1:ℝ) ≤ Module.finrank ℝ E by linarith)
  unfold radial
  rw [intervalIntegral.integral_of_le hr.le, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr'
  have h : 0 < r := hr'
  dsimp only [shellProfile]
  by_cases hle : r ≤ R
  · rw [if_pos hle, indicator_of_mem (show r ∈ Iic R from hle)]
    rw [← Real.rpow_natCast, Nat.cast_sub natle, Nat.cast_one, dim, ← mul_assoc,
      ← Real.rpow_add h, mul_sub, ← Real.rpow_add h,
      show d-1+(p-2)+(2-d) = p-1 by ring,show d-1+(p-2) = d+p-3 by ring,mul_comm _ (R ^ (2-d))]
  · rw [if_neg hle, indicator_of_not_mem (show r ∉ Iic R from hle), mul_zero]

theorem polar_nonneg (dim : (Module.finrank ℝ E : ℝ) = d)
    (hd : 2 < d) (hp : 0 < p) (hr : 0 < R) (ha : 0 < area m) :
    (∫⁻ x, ENNReal.ofReal (shellProfile d p R ‖x‖) ∂m) =
      ENNReal.ofReal (area m * radial d p R) := by
  have pos : 0 < area m * radial d p R := by
    rw [radial_eval hd hp hr]
    have hx : 0 < d+p-2 := by linarith
    have hy : 0 < d-2 := by linarith
    positivity
  have hi : Integrable (fun x => shellProfile d p R ‖x‖) m := by
    by_contra hn
    exact pos.ne' ((polar_eval m dim hd hr p).symm.trans (integral_undef hn))
  rw [← polar_eval m dim hd hr p]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [show ∀ᵐ x ∂m, x ≠ (0:E) from ae_iff.mpr (by simp)] with x hx
  dsimp only [Pi.zero_apply, shellProfile]
  split
  · next h =>
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) h (by linarith)))
  · exact le_rfl

end

/-! ## The Newtonian defect and its support -/

section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {J K : Measure E} {d p : ℝ}

/-- Newtonian kernel with unit prefactor and its single-step defect. -/
def newton (d : ℝ) (x : E) : ℝ≥0∞ :=
  if x = 0 then ⊤ else ENNReal.ofReal (‖x‖ ^ (2-d))
def gap (d : ℝ) (x y : E) := newton d y - newton d x
def defect (d : ℝ) (J : Measure E) (y : E) := ∫⁻ x, gap d x y ∂J

/-- The shell formula required on the convolution powers. -/
def ShellLaw (d : ℝ) (J : Measure E) : Prop :=
  ∀ x ≠ (0:E), ∀ n, pot (steps J n) (newton d) x =
    ∫⁻ y, min (newton d x) (newton d y) ∂steps J n

theorem newton_meas (d : ℝ) : Measurable (newton d : E → ℝ≥0∞) := by
  unfold newton
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem gap_meas (d : ℝ) : Measurable (Function.uncurry (gap d : E → E → ℝ≥0∞)) := by
  unfold Function.uncurry gap
  exact ((newton_meas d).comp measurable_snd).sub ((newton_meas d).comp measurable_fst)

omit [MeasurableSpace E] [BorelSpace E] in
theorem newton_anti (hd : 2 < d) {x y : E} (h : ‖x‖ < ‖y‖) :
    newton d y < newton d x := by
  have hy := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) h)
  by_cases hx : x = 0
  · simp [newton,hx,hy]
  simp only [newton, if_neg hx, if_neg hy]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)).mpr
    (Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hx) h (by linarith))

omit [MeasurableSpace E] [BorelSpace E] in
theorem newton_mono (hd : 2 < d) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    newton d y ≤ newton d x := by
  rcases h.eq_or_lt with e|l
  · have h0 : x = 0 ↔ y = 0 := by rw [← norm_eq_zero,e,norm_eq_zero]
    simp only [newton,h0,e,le_refl]
  · exact (newton_anti hd l).le

def reach (J : Measure E) := essSup (radiusPower 1) J

theorem defect_pos (hd : 2 < d) (y : E) :
    0 < defect d J y ↔ radiusPower 1 y < reach J := by
  have mg : Measurable (fun x => gap d x y) :=
    (gap_meas d).comp (measurable_id.prodMk measurable_const)
  have eq (x : E) : gap d x y = 0 ↔ radiusPower 1 x ≤ radiusPower 1 y := by
    unfold gap radiusPower
    rw [tsub_eq_zero_iff_le,Real.rpow_one,Real.rpow_one,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
    exact ⟨fun h => le_of_not_gt fun l => not_le.mpr (newton_anti hd l) h, newton_mono hd⟩
  rw [← not_le,← not_le,not_iff_not,nonpos_iff_eq_zero,defect,lintegral_eq_zero_iff mg]
  constructor
  · exact fun h => essSup_le_of_ae_le _ (h.mono fun x hx => (eq x).mp hx)
  · intro h
    filter_upwards [ae_le_essSup (μ := J) (f := radiusPower 1)] with x hx
    exact (eq x).mpr (hx.trans h)

variable [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    {m : Measure E} [m.IsAddHaarMeasure]

theorem inside_reach (hj : J ≪ m) :
    ∀ᵐ x ∂J, x ≠ 0 ∧ radiusPower 1 x < reach J := by
  have null : ∀ᵐ x ∂J, x ∉ Metric.sphere (0:E) (reach J).toReal :=
    ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hj (m.addHaar_sphere 0 (reach J).toReal))
  filter_upwards [ae_le_essSup (μ := J) (f := radiusPower 1), null,
    show ∀ᵐ x ∂J, x ≠ 0 from ae_iff.mpr (by simpa using hj (measure_singleton (μ := m) (0:E)))]
      with x hx ne nz
  refine ⟨nz,lt_of_le_of_ne hx ?_⟩
  intro h
  apply ne
  rw [Metric.mem_sphere,dist_zero_right,← h,radiusPower,Real.rpow_one,
    ENNReal.toReal_ofReal (norm_nonneg _)]

theorem build_shell [IsProbabilityMeasure J] (hd : 2 < d)
    (hj : J ≪ m) (law : ShellLaw d J) : ShellData J (newton d) (defect d J) := by
  have mg := gap_meas (E := E) d
  have hz : defect d J 0 = ⊤ := by
    unfold defect
    calc
      _ = ∫⁻ _ : E, (⊤ : ℝ≥0∞) ∂J := by
        apply lintegral_congr_ae
        filter_upwards [inside_reach hj] with x hx
        simp [gap,newton,hx.1]
      _ = _ := by simp
  refine ⟨?_,?_,hz,fun x hx n => (law x hx n).le,?_,?_⟩
  · exact (show Measurable (fun t : E × E => gap d t.2 t.1) from
      mg.comp measurable_swap).lintegral_prod_right
  · intro x
    by_cases h : x = 0
    · simp [h,hz,newton]
    have e := law x h 1
    rw [steps,steps,Measure.conv_dirac_zero] at e
    rw [defect,e,← lintegral_add_left (show Measurable (fun y => gap d y x) from
      mg.comp (measurable_id.prodMk measurable_const))]
    simp [gap,tsub_add_min]
  · simp_rw [defect_pos hd]
    have ct : Continuous (radiusPower 1 : E → ℝ≥0∞) := by
      unfold radiusPower
      simp only [Real.rpow_one]
      exact ENNReal.continuous_ofReal.comp continuous_norm
    exact isOpen_lt ct continuous_const
  · obtain ⟨x,hx,lt⟩ := (inside_reach hj).exists
    have hn := norm_pos_iff.mpr hx
    obtain ⟨y,hy⟩ := exists_norm_eq E (half_pos hn).le
    refine ⟨defect d J x, ((defect_pos hd x).mpr lt).ne',Metric.ball 0 ‖x‖,Metric.isOpen_ball,
      Metric.mem_ball_self hn,⟨y,?_,norm_pos_iff.mp (hy.symm ▸ half_pos hn)⟩,?_⟩
    · rw [Metric.mem_ball,dist_zero_right,hy]
      linarith
    · intro z h
      rw [Metric.mem_ball,dist_zero_right] at h
      exact lintegral_mono (fun _ => tsub_le_tsub_right (newton_anti hd h).le _)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem newton_decay (hd : 2 < d) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ C : Set E, IsCompact C ∧ ∀ y ∉ C, newton d y ≤ δ := by
  have t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_rpow_neg_atTop (show 0 < d-2 by linarith))
  rw [ENNReal.ofReal_zero] at t
  obtain ⟨R,hR,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and (t.eventually (gt_mem_nhds hδ))).exists
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hy
  rw [newton, if_neg (norm_pos_iff.mp (hR.trans hy)),show 2-d = -(d-2) by ring]
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hR hy.le (by linarith))).trans hh.le

end

/-! ## Comparison for Newtonian kernels -/

section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {m : Measure E} [m.IsAddHaarMeasure] {d p B : ℝ} {J K Q : Measure E}

omit [BorelSpace E] in
theorem area_pos (m : Measure E) [m.IsAddHaarMeasure] : 0 < area m := by
  apply mul_pos (by exact_mod_cast Module.finrank_pos)
  exact ENNReal.toReal_pos (Metric.measure_ball_pos m 0 one_pos).ne'
    measure_ball_lt_top.ne

def RieszLaw (d p B : ℝ) (Q : Measure E) : Prop :=
  ∀ y ≠ (0:E), (∫⁻ z, newton d (z-y) ∂Q) = ENNReal.ofReal (B*‖y‖^(p-2))

omit [Nontrivial E] in
theorem critical_riesz : RieszLaw 3 1 1 (Measure.dirac (0:E)) := by
  intro y hy
  rw [lintegral_dirac,zero_sub,newton,if_neg (neg_ne_zero.mpr hy),norm_neg,one_mul]
  norm_num

theorem build_polar (dim : (Module.finrank ℝ E : ℝ) = d)
    (hd : 2 < d) (hp : 0 < p) (hB : 0 < B) (hj : J ≪ m)
    (q : RieszLaw d p B Q) :
    PolarData m Q J (newton d) (defect d J) d p (B * area m * (d-2)) (gap d) := by
  refine ⟨gap_meas d,fun _ => rfl,?_⟩
  filter_upwards [inside_reach hj] with x hx
  have xp := norm_pos_iff.mpr hx.1
  refine ⟨xp,?_⟩
  calc
    _ = ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (shellProfile d p ‖x‖ ‖y‖) ∂m := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ y ∂m, y ≠ (0:E) from ae_iff.mpr (by simp)] with y hy
      rw [q y hy,ENNReal.ofReal_mul hB.le,mul_assoc]
      unfold shellProfile gap
      by_cases h : ‖y‖ ≤ ‖x‖
      · rw [if_pos h,newton,newton,if_neg hy,if_neg hx.1,
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) _),
          ENNReal.ofReal_sub _ (Real.rpow_nonneg (norm_nonneg x) _)]
      · rw [if_neg h,tsub_eq_zero_of_le (newton_mono hd (le_of_not_ge h)),mul_zero,
          ENNReal.ofReal_zero]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, polar_nonneg m dim hd hp xp (area_pos m),
        ← ENNReal.ofReal_mul hB.le,mul_div_cancel_right₀ _ (show d-2 ≠ 0 by linarith),mul_assoc]

/-- Domination on bounded Borel sets suffices. -/
def Dom (H G : Measure E) : Prop :=
  ∀ s : Set E, MeasurableSet s → Bornology.IsBounded s → G s ≤ H s

omit [Nontrivial E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem extend_dom {H G : Measure E} (h : Dom H G) : G ≤ H := by
  apply Measure.le_iff.mpr
  intro s ms
  have mono : Monotone (fun n : ℕ => Metric.ball (0:E) (n:ℝ) ∩ s) :=
    fun _ _ hle => inter_subset_inter_left _ (Metric.ball_subset_ball (by exact_mod_cast hle))
  have t := tendsto_measure_iUnion_atTop (μ := G) mono
  simp only [← iUnion_inter, Metric.iUnion_ball_nat,univ_inter] at t
  apply le_of_tendsto t
  exact Eventually.of_forall fun n => (h _ (measurableSet_ball.inter ms)
    (Metric.isBounded_ball.subset inter_subset_left)).trans (measure_mono inter_subset_right)

variable [IsProbabilityMeasure J] [IsProbabilityMeasure K]

theorem transient (hd : 2 < d) (hj : J ≪ m) (sj : ShellLaw d J) :
    IsLocallyFiniteMeasure (visits J) := by
  have j := build_shell hd hj sj
  apply local_fin j.meas _ j.lower
  intro x hx
  apply (potential_bound j.meas (newton_meas d) j.shell x).trans_lt
  simp [newton,hx]

/-- Positive implication with the angular and kernel identities supplied separately.
    The critical case needs only the angular identities. -/
theorem walk_comparison [SFinite Q] (dim : (Module.finrank ℝ E : ℝ) = d)
    (hd : 2 < d) (hp : 0 < p) (hB : 0 < B)
    (hj : J ≪ m) (hk : K ≪ m) (sj : ShellLaw d J) (sk : ShellLaw d K)
    (q : RieszLaw d p B Q)
    (hq : Q.IsOpenPosMeasure ∨ (Q = Measure.dirac 0 ∧ p = 1))
    (ne : J ≠ K) (dom : Dom (visits J) (visits K)) (fin : moment p J ≠ ⊤) :
    moment p J < moment p K := by
  apply comparison hd hp (mul_pos (mul_pos hB (area_pos m)) (sub_pos.mpr hd))
    (newton_meas d) (fun x hx => by simp [newton,hx]) (newton_decay hd)
    (build_shell hd hj sj) (build_shell hd hk sk)
    (build_polar dim hd hp hB hj q) (build_polar dim hd hp hB hk q) _ ne (extend_dom dom) fin
  rcases hq with h|⟨rfl,rfl⟩
  · exact Or.inl h
  refine Or.inr ⟨rfl,?_⟩
  by_cases j : reach J = ⊤
  · left
    intro x
    rw [defect_pos hd,j]
    exact ENNReal.ofReal_lt_top
  by_cases k : reach K = ⊤
  · right; left
    intro x
    rw [defect_pos hd,k]
    exact ENNReal.ofReal_lt_top
  right; right
  refine ⟨min (reach J) (reach K), (lt_of_le_of_lt (min_le_left _ _) (lt_top_iff_ne_top.mpr j)).ne,
    ?_,?_,?_,?_⟩
  · rcases le_total (reach J) (reach K) with h|h
    · rw [min_eq_left h]
      exact Or.inl ((inside_reach hj).mono fun _ hx => hx.2)
    · rw [min_eq_right h]
      exact Or.inr ((inside_reach hk).mono fun _ hx => hx.2)
  · intro x hx
    simp only [defect_pos hd]
    exact lt_min_iff.mp hx
  · filter_upwards [inside_reach hj] with x hx
    rw [defect_pos hd]
    simpa only [radiusPower,norm_neg] using hx.2
  · filter_upwards [inside_reach hk] with x hx
    rw [defect_pos hd]
    simpa only [radiusPower,norm_neg] using hx.2

theorem critical_comparison (dim : Module.finrank ℝ E = 3)
    (hj : J ≪ m) (hk : K ≪ m) (sj : ShellLaw 3 J) (sk : ShellLaw 3 K)
    (ne : J ≠ K) (dom : Dom (visits J) (visits K)) (fin : moment 1 J ≠ ⊤) :
    moment 1 J < moment 1 K :=
  walk_comparison (by exact_mod_cast dim) (by norm_num) one_pos one_pos hj hk sj sk
    critical_riesz (Or.inr ⟨rfl,rfl⟩) ne dom fin

end

/-! ## Convergence, rotation, and scaling of the Riesz integral -/

section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {a b d p : ℝ}

/-- Radial majorant with separate exponents at zero and infinity. -/
def twoPower (a b r : ℝ) := if r ≤ 1 then r^a else r^b

theorem twoPower_integrable (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (ha : -d < a) (hb : b < -d) :
    Integrable (fun x : E => twoPower a b ‖x‖) := by
  let F := fun r : ℝ => r^(Module.finrank ℝ E - 1) * twoPower a b r
  have natle : 1 ≤ Module.finrank ℝ E := by
    exact_mod_cast (show (1:ℝ) ≤ Module.finrank ℝ E by linarith)
  have aa : -1 < d-1+a := by linarith
  have bb : d-1+b < -1 := by linarith
  have L : EqOn F (fun r => r^(d-1+a)) (Ioc 0 1) := by
    intro r hr
    simp only [F,twoPower,if_pos hr.2,← Real.rpow_natCast, Nat.cast_sub natle,Nat.cast_one,dim,
      Real.rpow_add hr.1]
  have R : EqOn F (fun r => r^(d-1+b)) (Ioi 1) := by
    intro r hr
    have r1 : 1 < r := hr
    simp only [F,twoPower,if_neg (not_le.mpr r1),← Real.rpow_natCast, Nat.cast_sub natle,
      Nat.cast_one,dim, Real.rpow_add (zero_lt_one.trans r1)]
  have l := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' aa)
  have l' : IntegrableOn F (Ioc 0 1) :=
    l.congr_fun L.symm measurableSet_Ioc
  have r' : IntegrableOn F (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt bb one_pos).congr_fun R.symm measurableSet_Ioi
  have pos : 0 < ∫ r in Ioi (0:ℝ), F r := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (by exact Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi l' r',setIntegral_congr_fun measurableSet_Ioc L,
      setIntegral_congr_fun measurableSet_Ioi R,← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (.inl aa),integral_Ioi_rpow_of_lt bb one_pos,Real.one_rpow,Real.one_rpow,
      Real.zero_rpow (by linarith : d-1+a+1 ≠ 0),sub_zero]
    exact add_pos (div_pos one_pos (by linarith)) (div_pos_of_neg_of_neg (by norm_num) (by linarith))
  by_contra hn
  have e := integral_undef hn
  rw [integral_fun_norm_addHaar] at e
  simp only [smul_eq_mul,nsmul_eq_mul,← mul_assoc] at e
  exact (mul_pos (area_pos (volume : Measure E)) pos).ne' e

theorem twoPower_bound {r s : ℝ} (hr : 0 ≤ r) (rs : r ≤ s) (hs : 1 ≤ r+s)
    (hb : b < 0) (a : ℝ) :
    r^a * s^b ≤ (1/2:ℝ)^b * twoPower a (a+b) r := by
  unfold twoPower
  split
  · rw [mul_comm _ (r^a)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by linarith) hb.le) (Real.rpow_nonneg hr _)
  · next h =>
    have rp : 0 < r := by linarith
    have h1 : 1 ≤ (1/2:ℝ)^b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (by norm_num) (by norm_num) hb.le
    rw [Real.rpow_add rp]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos rp rs hb.le)
      (Real.rpow_nonneg hr a)).trans (le_mul_of_one_le_left (by positivity) h1)

def integrand (a b : ℝ) (y z : E) := ‖z‖^a * ‖z-y‖^b
def kernelMass (a b : ℝ) (y : E) := ∫⁻ z, ENNReal.ofReal (integrand a b y z)

theorem kernel_finite (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 2 < d)
    (ha : -d < a) (hb : -d < b) (ha' : a < 0) (hb' : b < 0)
    (hab : a+b < -d) {y : E} (hy : ‖y‖ = 1) :
    kernelMass a b y < ⊤ := by
  have l := (twoPower_integrable dim (by linarith) ha hab).const_mul ((1/2:ℝ)^b)
  have r := ((twoPower_integrable dim (by linarith) hb hab).comp_sub_right y).const_mul ((1/2:ℝ)^a)
  apply Integrable.lintegral_lt_top
  apply (l.add r).mono' (Measurable.aestronglyMeasurable (by unfold integrand; fun_prop))
  apply Eventually.of_forall
  intro z
  have h : 1 ≤ ‖z‖ + ‖z-y‖ := by
    rw [← hy,← norm_neg,show -y = (z-y)-z by abel,add_comm]
    exact norm_sub_le _ _
  have nn (s t : ℝ) (v : E) : 0 ≤ twoPower s t ‖v‖ := by
    unfold twoPower
    split <;> positivity
  simp only [Pi.add_apply,integrand,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ ‖z‖^a * ‖z-y‖^b by positivity)]
  rcases le_total ‖z‖ ‖z-y‖ with e|e
  · exact (twoPower_bound (norm_nonneg _) e h hb' a).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (nn _ _ _)))
  · rw [mul_comm (‖z‖^a)]
    have t := twoPower_bound (norm_nonneg _) e (by linarith) ha' b
    rw [add_comm b a] at t
    exact t.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (nn _ _ _)))

theorem kernel_pos (a b : ℝ) (y : E) : 0 < kernelMass a b y := by
  rw [kernelMass,← not_le,nonpos_iff_eq_zero,lintegral_eq_zero_iff (by unfold integrand; fun_prop)]
  intro h
  obtain ⟨x,hx,nx,ny⟩ := (h.and ((show ∀ᵐ x : E, x ≠ 0 from ae_iff.mpr (by simp)).and
    (show ∀ᵐ x : E, x ≠ y from ae_iff.mpr (by simp)))).exists
  have xp := norm_pos_iff.mpr nx
  have yp := norm_pos_iff.mpr (sub_ne_zero.mpr ny)
  exact (ENNReal.ofReal_pos.mpr (show 0 < integrand a b y x by unfold integrand; positivity)).ne' hx

omit [Nontrivial E] in
theorem kernel_rotate {x y : E} (h : ‖x‖ = ‖y‖) (a b : ℝ) :
    kernelMass a b y = kernelMass a b x := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  unfold kernelMass
  rw [← e.measurePreserving.lintegral_comp (show Measurable
    (fun z => ENNReal.ofReal (integrand a b y z)) by unfold integrand; fun_prop)]
  apply lintegral_congr
  intro z
  simp only [integrand,← he,← map_sub,e.norm_map]

omit [Nontrivial E] in
theorem kernel_scale (dim : (Module.finrank ℝ E : ℝ) = d) {r : ℝ} (hr : 0 < r)
    (x : E) (a b : ℝ) :
    kernelMass a b (r • x) = ENNReal.ofReal (r^(d+(a+b))) * kernelMass a b x := by
  let f := fun z => ENNReal.ofReal (integrand a b (r • x) z)
  have mf : Measurable f := by unfold f integrand; fun_prop
  have e := lintegral_map (μ := (volume : Measure E)) mf
    (show Measurable (fun z : E => r • z) by fun_prop)
  rw [Measure.map_addHaar_smul _ hr.ne',lintegral_smul_measure,smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← Real.rpow_natCast,dim,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _)] at e
  have scale (z : E) : f (r • z) = ENNReal.ofReal (r^(a+b)) * ENNReal.ofReal (integrand a b x z) := by
    unfold f integrand
    rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      Real.mul_rpow hr.le (norm_nonneg _),Real.mul_rpow hr.le (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),Real.rpow_add hr]
    congr 1
    ring
  simp_rw [scale] at e
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at e
  rw [Real.rpow_add hr,ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),mul_assoc]
  unfold kernelMass
  rw [← e,← mul_assoc,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne' ENNReal.ofReal_ne_top,one_mul]

/-- Existence and strict positivity of the Riesz convolution constant, with no
    assumed formula for the integral. -/
theorem strict_riesz (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 2 < d)
    (hp : p < 2) (hr : 4 < d+p) :
    ∃ B : ℝ, 0 < B ∧ RieszLaw d p B ((volume : Measure E).withDensity (radiusPower (p-4))) := by
  obtain ⟨x,hx⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
  have fin := kernel_finite (a := p-4) (b := 2-d) dim hd (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hx
  refine ⟨(kernelMass (p-4) (2-d) x).toReal,
    ENNReal.toReal_pos (kernel_pos _ _ _).ne' fin.ne,?_⟩
  intro y hy
  have yp := norm_pos_iff.mpr hy
  calc
    _ = kernelMass (p-4) (2-d) y := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold radiusPower; fun_prop)
        (show Measurable (fun z : E => newton d (z-y)) from (newton_meas d).comp (measurable_id.sub measurable_const))]
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ z : E, z ≠ y from ae_iff.mpr (by simp)] with z hz
      simp only [Pi.mul_apply, radiusPower,integrand,newton,if_neg (sub_ne_zero.mpr hz),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    _ = kernelMass (p-4) (2-d) (‖y‖ • x) :=
      kernel_rotate (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos yp,hx,mul_one]) _ _
    _ = _ := by
      rw [kernel_scale dim yp,show d+(p-4+(2-d)) = p-2 by ring,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal fin.ne,mul_comm]

theorem density_open (a : ℝ) :
    ((volume : Measure E).withDensity (radiusPower a)).IsOpenPosMeasure := by
  have ha : (volume : Measure E) ≪ volume.withDensity (radiusPower a) := by
    apply withDensity_absolutelyContinuous' (Measurable.aemeasurable (by unfold radiusPower; fun_prop))
    filter_upwards [show ∀ᵐ z : E, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)).ne'
  exact ⟨fun s ho hs h => (ho.measure_pos volume hs).ne' (ha h)⟩

end

/-! ## Reduction of Theorem 1(i) to the classical shell theorem -/

section
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {J K : Measure E} {d p : ℝ}

def Isotropic (J : Measure E) := ∀ e : E ≃ₗᵢ[ℝ] E, J.map e = J

/-- The one geometric input. At every radius, there is a probability law
on that sphere whose potential agrees with Newton's shell formula off it.
There are no random walks or step laws in this proposition. -/
def NewtonShell (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] (d : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ σ : Measure E, IsProbabilityMeasure σ ∧
    (∀ᵐ x ∂σ, ‖x‖ = r) ∧
    ∀ y : E, ‖y‖ ≠ r → pot σ (newton d) y =
      min (ENNReal.ofReal (r^(2-d))) (newton d y)

omit [Nontrivial E] in
theorem iso_steps [IsProbabilityMeasure J] (ij : Isotropic J) (n : ℕ) :
    Isotropic (steps J n) := by
  intro e
  have me := e.continuous.measurable
  induction n with
  | zero => rw [steps,Measure.map_dirac me,map_zero]
  | succ n ih =>
    rw [steps]
    calc
      _ = (J.map e) ∗ ((steps J n).map e) := by
        unfold Measure.conv
        rw [Measure.map_map me measurable_add,Measure.map_prod_map _ _ me me,
          Measure.map_map measurable_add (me.prodMap me)]
        congr 1
        funext x
        simp [Function.comp]
      _ = _ := by rw [ij e,ih]

omit [Nontrivial E] in
theorem ac_steps [IsProbabilityMeasure J] (hj : J ≪ volume) (n : ℕ) :
    steps J (n+1) ≪ volume := by
  rw [steps,Measure.conv_comm]
  apply Measure.AbsolutelyContinuous.mk
  intro s ms h
  rw [Measure.conv,Measure.map_apply measurable_add ms,
    Measure.prod_apply (measurable_add ms)]
  have zero (x : E) : J ((fun y => x+y) ⁻¹' s) = 0 :=
    hj ((measure_preimage_add volume x s).trans h)
  change (∫⁻ x, J ((fun y => x+y) ⁻¹' s) ∂steps J n) = 0
  simp [zero]

omit [Nontrivial E] in
theorem radial_pot (d : ℝ) (ij : Isotropic J) {x y : E} (h : ‖x‖ = ‖y‖) :
    pot J (newton d) y = pot J (newton d) x := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  unfold pot
  have preserve : MeasurePreserving e J J := ⟨e.continuous.measurable,ij e⟩
  rw [← preserve.lintegral_comp (show Measurable (fun z => newton d (z+y)) from
    (newton_meas _).comp (measurable_id.add measurable_const))]
  apply lintegral_congr
  intro z
  simp [← he,← map_add,newton]

theorem shell_from_geometry [IsProbabilityMeasure J]
    (geom : NewtonShell E d) (hj : J ≪ volume) (ij : Isotropic J) : ShellLaw d J := by
  intro x hx n
  cases n with
  | zero => simp [steps,pot,newton]
  | succ n =>
    obtain ⟨σ,prob,sph,law⟩ := geom ‖x‖ (norm_pos_iff.mpr hx)
    have mn := newton_meas (E := E) d
    calc
      _ = ∫⁻ u, pot (steps J (n+1)) (newton d) u ∂σ := by
        rw [lintegral_congr_ae (show (fun u => pot (steps J (n+1)) (newton d) u) =ᵐ[σ]
          (fun _ => pot (steps J (n+1)) (newton d) x) from
          sph.mono fun _ hu => radial_pot d (iso_steps ij _) hu.symm)]
        simp
      _ = _ := by
        unfold pot
        rw [lintegral_lintegral_swap (by fun_prop)]
        apply lintegral_congr_ae
        have null : ∀ᵐ y ∂steps J (n+1), y ∉ Metric.sphere (0:E) ‖x‖ :=
          ae_iff.mpr (by simpa only [not_not,setOf_mem_eq] using (ac_steps hj n) (Measure.addHaar_sphere volume 0 ‖x‖))
        filter_upwards [null] with y hy
        rw [Metric.mem_sphere,dist_zero_right] at hy
        simpa only [pot,add_comm,newton,if_neg hx] using law y hy

/-- The positive half of Theorem 1, conditional on the geometric Newton shell theorem. -/
theorem positive_half [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (dim : (Module.finrank ℝ E : ℝ) = d)
    (hp : 0 < p) (lt : p < 2) (threshold : 4 ≤ d+p)
    (geom : NewtonShell E d)
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (ne : J ≠ K) (fin : moment p J ≠ ⊤) :
    IsLocallyFiniteMeasure (visits J) ∧ IsLocallyFiniteMeasure (visits K) ∧
      (Dom (visits J) (visits K) → moment p J < moment p K) := by
  have hd : 2 < d := by linarith
  have sj := shell_from_geometry geom hj ij
  have sk := shell_from_geometry geom hk ik
  refine ⟨transient hd hj sj,transient hd hk sk,?_⟩
  intro dom
  rcases threshold.eq_or_lt with h|h
  · have l : 2 < Module.finrank ℝ E := by exact_mod_cast (show (2:ℝ) < Module.finrank ℝ E by linarith)
    have u : Module.finrank ℝ E < 4 := by exact_mod_cast (show (Module.finrank ℝ E : ℝ) < 4 by linarith)
    have eq : Module.finrank ℝ E = 3 := by omega
    have dd : d = 3 := by rw [← dim,eq]; norm_num
    have pp : p = 1 := by linarith
    subst d
    rw [eq] at sj sk
    norm_num at sj sk
    subst p
    exact critical_comparison eq hj hk sj sk ne dom fin
  · obtain ⟨B,hB,law⟩ := strict_riesz dim hd lt h
    exact walk_comparison dim hd hp hB hj hk sj sk law (Or.inl (density_open _)) ne dom fin

/-- Corollary 4, derivative part, for the stated smooth radial representatives. -/
theorem force_from_equal_means [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 3 ≤ d)
    (geom : NewtonShell E d)
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (ne : J ≠ K) (fin : moment 1 J ≠ ⊤) (eq : moment 1 J = moment 1 K)
    {f g : ℝ → ℝ} (hf : Profile volume (visits J) f) (hg : Profile volume (visits K) g)
    (df : ∀ x > 0, DifferentiableAt ℝ f x) (dg : ∀ x > 0, DifferentiableAt ℝ g x)
    (dc : ContinuousOn (deriv (f-g)) (Ioi 0))
    (lim : Tendsto (f-g) atTop (𝓝 0)) :
    (∃ x > 0, -deriv g x < -deriv f x) ∧
    (∃ x > 0, -deriv f x < -deriv g x) ∧
    (∃ x > 0, -deriv f x = -deriv g x) := by
  have hkf : moment 1 K ≠ ⊤ := eq ▸ fin
  apply force_exchange hf hg _ _ df dg dc lim
  · intro h
    exact eq.symm.not_lt ((positive_half dim one_pos (by norm_num) (by linarith) geom
      hk hj ik ij ne.symm hkf).2.2 fun s _ _ => h s)
  · intro h
    exact eq.not_lt ((positive_half dim one_pos (by norm_num) (by linarith) geom
      hj hk ij ik ne fin).2.2 fun s _ _ => h s)

end

/-! ## The second moment limit -/

section
section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {J : Measure E} [IsProbabilityMeasure J]

omit [MeasurableSpace E] [BorelSpace E] in
theorem moment_envelope {p : ℝ} (h : p ∈ Ioo (0:ℝ) 2) (x : E) :
    radiusPower p x ≤ 1 + radiusPower 2 x := by
  unfold radiusPower
  rcases le_total ‖x‖ 1 with hl|hl
  · exact (ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (norm_nonneg _) hl h.1.le)).trans
      (le_add_right le_rfl)
  · exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hl h.2.le)).trans (le_add_left le_rfl)

omit [BorelSpace E] in
theorem envelope_finite (fin : moment 2 J ≠ ⊤) :
    (∫⁻ x, 1 + radiusPower 2 x ∂J) ≠ ⊤ := by
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_ne_top.mpr ⟨by simp,fin⟩

theorem moment_limit (fin : moment 2 J ≠ ⊤) :
    Tendsto (fun p : ℝ => moment p J) (𝓝[<] 2) (𝓝 (moment 2 J)) := by
  unfold moment
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun x => 1 + radiusPower 2 x) ?_ ?_ (envelope_finite fin) ?_
  · exact Eventually.of_forall fun p => by unfold radiusPower; fun_prop
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 2 by norm_num)] with p hp
    exact Eventually.of_forall (moment_envelope hp)
  · apply Eventually.of_forall
    intro x
    have ct : ContinuousAt (fun p : ℝ => ‖x‖ ^ p) 2 :=
      continuousAt_const.rpow continuousAt_id (Or.inr (by norm_num))
    exact (ENNReal.continuous_ofReal.continuousAt.comp ct).tendsto.mono_left nhdsWithin_le_nhds
end

/-- Weak inequality in Proposition 5, with the same geometric input. -/
theorem second_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K] {d : ℝ}
    (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 3 ≤ d)
    (geom : NewtonShell E d)
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (fin : moment 2 J ≠ ⊤) (fin' : moment 2 K ≠ ⊤) (dom : Dom (visits J) (visits K)) :
    moment 2 J ≤ moment 2 K := by
  by_cases eq : J = K
  · rw [eq]
  apply le_of_tendsto_of_tendsto (moment_limit fin) (moment_limit fin')
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num)] with p hp
  have pos := zero_lt_one.trans hp.1
  have f : moment p J ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono (moment_envelope ⟨pos,hp.2⟩))
      (lt_top_iff_ne_top.mpr (envelope_finite fin))).ne
  exact ((positive_half dim pos hp.2 (by linarith [hp.1]) geom hj hk ij ik eq f).2.2 dom).le

end

/-! ## The scaled variation integral and its signs -/

section
/-- The scaled expression in (8). A is the product of the two Fourier
factors D(u/R) and the transform of the tilted Gaussian. -/
def variation (d β : ℝ) (L : ℝ → ℝ) (A : ℝ → ℝ → ℝ → ℝ) (R t θ : ℝ) :=
  ∫ u in Ioi (0:ℝ), (L (u/R))^2 * tiltFn d β θ u / (1+t*A R θ u)

variable {L : ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {c d β R t θ : ℝ}

theorem denom_lower {x : ℝ} (ht : |t| < 1/4) (hx : |x| ≤ 2) :
    (1:ℝ)/2 < 1 + t*x := by
  have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx ht (abs_nonneg _) (by norm_num : (0:ℝ) < 2)
  rw [mul_comm,← abs_mul] at h
  linarith [(abs_lt.mp h).1]

theorem variation_bound (hL : ∀ k > 0, |L k| ≤ c)
    (ha : ∀ R θ u : ℝ, 0 < R → θ ∈ Icc (0:ℝ) 1 → 0 < u → |A R θ u| ≤ 2)
    (hr : 0 < R) (ht : |t| < 1/4) (hθ : θ ∈ Icc (0:ℝ) 1)
    {u : ℝ} (hu : 0 < u) :
    ‖(L (u/R))^2 * tiltFn d β θ u / (1+t*A R θ u)‖ ≤
     (2*c^2) * (‖tiltFn d β 0 u‖ + ‖tiltFn d β 1 u‖) := by
  have low := denom_lower ht (ha R θ u hr hθ hu)
  have pos : 0 < 1 + t * A R θ u := by linarith
  have htlt : ‖tiltFn d β θ u‖ ≤ ‖tiltFn d β 0 u‖ + ‖tiltFn d β 1 u‖ := by
    have eq : tiltFn d β θ u = (1-θ)*tiltFn d β 0 u + θ*tiltFn d β 1 u := by
      unfold tiltFn
      ring
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul, Real.norm_eq_abs (1-θ),Real.norm_eq_abs θ,
      abs_of_nonneg (sub_nonneg.mpr hθ.2),abs_of_nonneg hθ.1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hθ.1]))
      (mul_le_of_le_one_left (norm_nonneg _) hθ.2)
  rw [norm_div,norm_mul,Real.norm_eq_abs (1+_),abs_of_pos pos,Real.norm_eq_abs (_^2),
    abs_pow,div_le_iff₀ pos]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hL _ (div_pos hu hr)) 2)
    htlt (norm_nonneg _) (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left low.le (by positivity))
  exact le_of_eq (by ring)

/-- The signs at two interior tilts, with continuity proved by domination.
No Fourier inversion or existence of step densities is asserted here. -/
theorem variation_signs (hd : 0 < d) (ht : d < β) (hc : 0 < c)
    (ml : Measurable L) (hL : ∀ k > 0, |L k| ≤ c)
    (asymp : Tendsto L (𝓝[>] 0) (𝓝 c))
    (ma : ∀ R θ, Measurable (A R θ))
    (ha : ∀ R θ u : ℝ, 0 < R → θ ∈ Icc (0:ℝ) 1 → 0 < u → |A R θ u| ≤ 2)
    (ca : ∀ R u : ℝ, 0 < R → 0 < u → ContinuousOn (fun θ => A R θ u) (Icc 0 1))
    (P : ℝ → ℝ → Prop)
    (valid : ∀ R : ℝ, 0 < R → ∀ᶠ t in 𝓝[>] (0:ℝ), P R t) :
    ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ P R t ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      ψ ∈ Ioo (0:ℝ) 1 ∧ variation d β L A R t θ = 0 ∧ variation d β L A R t ψ < 0 := by
  let M := fun u => (2*c^2) * (‖tiltFn d β 0 u‖ + ‖tiltFn d β 1 u‖)
  have im : IntegrableOn M (Ioi 0) :=
    ((tilt_integrable (hd.trans ht) d 0).norm.add
      (tilt_integrable (hd.trans ht) d 1).norm).const_mul _
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/4 :=
    (continuous_abs.continuousAt.tendsto).eventually (gt_mem_nhds (by norm_num))
  let I := fun R t θ => if 0 < R then variation d β L A R t θ else 0
  suffices ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ P R t ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      ψ ∈ Ioo (0:ℝ) 1 ∧ I R t θ = 0 ∧ I R t ψ < 0 by
    obtain ⟨R,t,θ,ψ,hr,pt,v,hθ,hψ,e,l⟩ := this
    exact ⟨R,t,θ,ψ,hr,pt,v,hθ,hψ,by simpa [I,hr] using e,by simpa [I,hr] using l⟩
  apply select_parameters hd ht (pow_pos hc 2) I P
  · intro θ _
    apply (scaled_limit ml hL asymp (hd.trans ht) d θ).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    simp [I,hr,variation]
  · intro R θ hθ
    by_cases hr : 0 < R
    · simp only [I, if_pos hr, variation]
      refine continuousAt_of_dominated (bound := M) ?_ ?_ im ?_
      · apply Eventually.of_forall
        intro t
        have := ma R θ
        exact Measurable.aestronglyMeasurable (by unfold tiltFn gaussFn; fun_prop)
      · filter_upwards [small] with t tsmall
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact variation_bound hL ha hr tsmall hθ hu
      · apply Eventually.of_forall
        intro u
        apply ContinuousAt.div
        · exact continuousAt_const
        · fun_prop
        · norm_num
    · simp only [I,if_neg hr]
      exact continuousAt_const
  · intro R hr
    filter_upwards [valid R hr,small.filter_mono nhdsWithin_le_nhds] with t ok st
    refine ⟨ok,?_⟩
    simp only [I, if_pos hr, variation]
    refine continuousOn_of_dominated (bound := M) ?_ ?_ im ?_
    · intro θ _
      have := ma R θ
      exact Measurable.aestronglyMeasurable (by unfold tiltFn gaussFn; fun_prop)
    · intro θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact variation_bound hL ha hr st hθ hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      apply ContinuousOn.div
      · unfold tiltFn
        exact (show Continuous (fun θ : ℝ => (L (u/R))^2 *
          (gaussFn β u * (1-θ*u^2/d))) by fun_prop).continuousOn
      · exact continuousOn_const.add (continuousOn_const.mul (ca R u hr hu))
      · intro θ hθ
        exact (lt_trans (by norm_num) (denom_lower st (ha R θ u hr hθ hu))).ne'

def gaussianFactor (d θ u : ℝ) := Real.exp (-(1/2:ℝ)*u^(2:ℝ)) * (1-θ*u^2/d)

theorem gaussianFactor_bound (hd : 1 ≤ d) (hθ : θ ∈ Icc (0:ℝ) 1) (u : ℝ) :
    |gaussianFactor d θ u| ≤ 1 := by
  have dp := zero_lt_one.trans_le hd
  have mul := mul_le_mul_of_nonneg_right hθ.2 (sq_nonneg u)
  have top : θ*u^2/d ≤ u^2 := (div_le_iff₀ dp).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg u)])
  have bot := div_nonneg (mul_nonneg hθ.1 (sq_nonneg u)) dp.le
  have e : u^2-1 ≤ Real.exp (u^2/2) := by
    rw [show u^2/2 = u^2/4 + u^2/4 by ring,Real.exp_add]
    nlinarith [Real.add_one_le_exp (u^2/4), Real.exp_pos (u^2/4),sq_nonneg (u^2/4-1)]
  unfold gaussianFactor
  rw [Real.rpow_two,show -(1/2:ℝ)*u^2 = -(u^2/2) by ring,Real.exp_neg,abs_mul,
    abs_of_pos (inv_pos.mpr (Real.exp_pos _)), inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.add_one_le_exp (u^2/2),sq_nonneg u]⟩

/-- Exact Fourier factors for the Gaussian tilt. P may require that the
    perturbed law exists for all tilts at the chosen scale and amplitude. -/
theorem gaussian_signs {D : ℝ → ℝ} (hd : 1 ≤ d) (ht : d < β) (hc : 0 < c)
    (ml : Measurable L) (hL : ∀ k > 0, |L k| ≤ c)
    (asymp : Tendsto L (𝓝[>] 0) (𝓝 c))
    (md : Measurable D) (bd : ∀ k > 0, |D k| ≤ 2)
    (P : ℝ → ℝ → Prop)
    (valid : ∀ R : ℝ, 0 < R → ∀ᶠ t in 𝓝[>] (0:ℝ), P R t) :
    let I := variation d β L (fun R θ u => D (u/R) * gaussianFactor d θ u)
    ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ P R t ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      ψ ∈ Ioo (0:ℝ) 1 ∧ I R t θ = 0 ∧ I R t ψ < 0 := by
  apply variation_signs (zero_lt_one.trans_le hd) ht hc ml hL asymp _ _ _ P valid
  · intro R θ
    unfold gaussianFactor
    fun_prop
  · intro R θ u hr hθ hu
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gaussianFactor_bound hd hθ u)).trans
      (bd _ (div_pos hu hr))
  · intro R u _ _
    unfold gaussianFactor
    exact (show Continuous (fun θ : ℝ => D (u/R) *
      (Real.exp (-(1/2:ℝ)*u^(2:ℝ)) * (1-θ*u^2/d))) by fun_prop).continuousOn

end

/-! ## Maximum principle -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace

theorem curvature_max {f g : ℝ → ℝ} {a : ℝ}
    (hm : IsLocalMax f 0) (hg : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (ha : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! h
  have gz := hm.hasDerivAt_eq_zero hg.self_of_nhds
  have p := ((hasDerivAt_iff_tendsto_slope_zero.mp ha).mono_left
    (nhdsGT_le_nhdsNE 0)).eventually (lt_mem_nhds h)
  have m : ∀ᶠ t in 𝓝 0, f t ≤ f 0 := hm
  obtain ⟨δ,hd,s⟩ := Metric.mem_nhds_iff.mp
    ((hg.and m).and (eventually_nhdsWithin_iff.mp p))
  obtain ⟨t,ht,td⟩ := exists_between hd
  have st (x : ℝ) (hx : x ∈ Icc 0 t) := s (show x ∈ ball (0:ℝ) δ by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]; exact hx.2.trans_lt td)
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun x hx => (st x hx).1.1.continuousAt.continuousWithinAt)
    (fun x hx => (st x (Ioo_subset_Icc_self hx)).1.1)
  have pos := (st u (Ioo_subset_Icc_self hu)).2 hu.1
  simp only [zero_add,gz,sub_zero,smul_eq_mul,eq] at pos
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (st t ⟨ht.le,le_rfl⟩).1.2) ht.le))) pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lineD (x e : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => x + u • e) e t := by
  simpa using ((hasDerivAt_id' t).smul_const e).const_add x

theorem lineInner {x e : E} (he : ‖e‖ = 1) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ⟪x + u • e,e⟫) 1 t := by
  simpa [real_inner_self_eq_norm_sq,he] using
    (lineD x e t).inner ℝ (hasDerivAt_const t e)

variable [FiniteDimensional ℝ E] [Nontrivial E]
def HarmonicAt (F : E → ℝ) (x : E) :=
  ∃ a : Fin (Module.finrank ℝ E) → ℝ, (∑ i, a i) = 0 ∧
    ∀ i, ∃ g : ℝ → ℝ,
    (∀ᶠ t in 𝓝 0, HasDerivAt (fun u : ℝ => F (x + u • stdOrthonormalBasis ℝ E i)) (g t) t) ∧
    HasDerivAt g (a i) 0

theorem max_boundary {F : E → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (ct : ContinuousOn F (closedBall 0 R))
    (har : ∀ x, ‖x‖ < R → HarmonicAt F x)
    (ε c : ℝ) (hp : 0 < ε) :
    ∃ x : E, ‖x‖ = R ∧ IsMaxOn (fun y => c*F y + ε*‖y‖^2) (closedBall 0 R) x := by
  let G := fun y => c*F y + ε*‖y‖^2
  have ctg : ContinuousOn G (closedBall 0 R) :=
    (continuousOn_const.mul ct).add (by fun_prop)
  obtain ⟨x,hx,m⟩ := (isCompact_closedBall (0:E) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hr⟩ ctg
  rw [mem_closedBall,dist_zero_right] at hx
  refine ⟨x,?_,m⟩
  by_contra hn
  have lt := lt_of_le_of_ne hx hn
  obtain ⟨a,sm,ha⟩ := har x lt
  have all (i : Fin (Module.finrank ℝ E)) : c*a i + ε*2 ≤ 0 := by
    let e := stdOrthonormalBasis ℝ E i
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
    obtain ⟨g,hg,hg'⟩ := ha i
    apply curvature_max (f := fun t : ℝ => G (x + t • e))
      (g := fun t => c*g t + ε*(2*⟪x+t • e,e⟫))
    · have ev : ∀ᶠ t : ℝ in 𝓝 0, x+t • e ∈ ball (0:E) R :=
        (show Continuous (fun t : ℝ => x+t • e) by fun_prop).continuousAt.eventually
          (isOpen_ball.eventually_mem (by simpa using lt))
      show ∀ᶠ t : ℝ in 𝓝 0, G (x + t • e) ≤ G (x + (0:ℝ) • e)
      filter_upwards [ev] with t ht
      simpa using m (ball_subset_closedBall ht)
    · filter_upwards [hg] with t ht
      exact (ht.const_mul c).add ((lineD x e t).norm_sq.const_mul ε)
    · simpa using (hg'.const_mul c).add (((lineInner (x := x) he 0).const_mul 2).const_mul ε)
  have tot := Finset.sum_nonpos (s := Finset.univ) fun i _ => all i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sm,mul_zero,zero_add,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at tot
  have : 0 < Module.finrank ℝ E := Module.finrank_pos
  exact (not_lt.mpr tot) (by positivity)

theorem radial_constant {F : E → ℝ} {y : E}
    (ct : ContinuousOn F (closedBall 0 ‖y‖))
    (har : ∀ x, ‖x‖ < ‖y‖ → HarmonicAt F x)
    (rad : ∀ x, ‖x‖ = ‖y‖ → F x = F y) : F y = F 0 := by
  have bound (c : ℝ) : c*F 0 ≤ c*F y := by
    have t : Tendsto (fun ε : ℝ => c*F y + ε*‖y‖^2) (𝓝[>] 0) (𝓝 (c*F y)) := by
      simpa using (show Continuous (fun ε : ℝ => c*F y + ε*‖y‖^2) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with ε hp
    obtain ⟨x,ex,m⟩ := max_boundary (norm_nonneg y) ct har ε c hp
    simpa [rad x ex,ex] using m (mem_closedBall_self (norm_nonneg y))
  linarith [bound 1,bound (-1)]
end

/-! ## Harmonicity of the Newton kernel -/

section
open MeasureTheory Filter Set Topology Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def NK (q : ℝ) (z : E) := (‖z‖^2 : ℝ)^q
def NG (q : ℝ) (e z : E) := 2*q*NK (q-1) z * ⟪z,e⟫
def NH (q : ℝ) (e z : E) := 2*q*(NK (q-1) z + 2*(q-1)*NK (q-2) z * ⟪z,e⟫^2)

theorem nk_deriv (q : ℝ) (x e : E) (t : ℝ) (h : x + t • e ≠ 0) :
    HasDerivAt (fun u : ℝ => NK q (x+u • e)) (NG q e (x+t • e)) t := by
  have d := ((lineD x e t).norm_sq.rpow_const (p := q)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))))
  unfold NG NK
  convert d using 1
  ring

theorem ng_deriv (q : ℝ) (x e : E) (he : ‖e‖ = 1) (t : ℝ) (h : x + t • e ≠ 0) :
    HasDerivAt (fun u : ℝ => NG q e (x+u • e)) (NH q e (x+t • e)) t := by
  have d := ((nk_deriv (q-1) x e t h).const_mul (2*q)).mul (lineInner (x := x) he t)
  unfold NG at d
  unfold NG NH
  convert d using 1
  rw [show q-1-1 = q-2 by ring]
  ring

omit [InnerProductSpace ℝ E] in
theorem nk_cont (q : ℝ) {x : E} (h : x ≠ 0) : ContinuousAt (NK q) x :=
  (continuousAt_id.norm.pow 2).rpow_const (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)))

theorem ng_cont (q : ℝ) (e : E) {x : E} (h : x ≠ 0) : ContinuousAt (NG q e) x :=
  (continuousAt_const.mul (nk_cont _ h)).mul (continuousAt_id.inner continuousAt_const)

theorem nh_cont (q : ℝ) (e : E) {x : E} (h : x ≠ 0) : ContinuousAt (NH q e) x :=
  continuousAt_const.mul ((nk_cont _ h).add ((continuousAt_const.mul (nk_cont _ h)).mul
    ((continuousAt_id.inner continuousAt_const).pow 2)))

variable [FiniteDimensional ℝ E]

theorem trace_zero (z : E) (hz : z ≠ 0) {q : ℝ}
    (hq : (Module.finrank ℝ E : ℝ) + 2*(q-1) = 0) :
    (∑ i, NH q (stdOrthonormalBasis ℝ E i) z) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have sq : (∑ i, ⟪z,b i⟫^2) = ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i),sq]
  have factor : NK (q-1) z = NK (q-2) z * ‖z‖^2 := by
    unfold NK
    rw [show q-1 = q-2+1 by ring,Real.rpow_add (pow_pos (norm_pos_iff.mpr hz) 2),Real.rpow_one]
  change (∑ i, NH q (b i) z) = 0
  unfold NH
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,sq,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,factor]
  linear_combination 2*q*NK (q-2) z*‖z‖^2 * hq
end

/-! ## Averaging derivatives -/

section
open MeasureTheory Filter Set Topology Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
   [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [IsProbabilityMeasure μ]
   {r : ℝ} {x : E} {k l : E → ℝ}

def avg (μ : Measure E) (k : E → ℝ) (x : E) := ∫ v, k (v+x) ∂μ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem sep_zero {v : E} (hv : v ∈ sphere (0:E) r) (hx : ‖x‖ < r) : v+x ≠ 0 := by
  rw [mem_sphere,dist_zero_right] at hv
  intro h
  rw [eq_neg_of_add_eq_zero_left h,norm_neg] at hv
  exact hx.ne hv

theorem avg_int (s : ∀ᵐ v ∂μ, v ∈ sphere (0:E) r)
    (ck : ∀ z ≠ 0, ContinuousAt k z) (hx : ‖x‖ < r) :
    Integrable (fun v => k (v+x)) μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem s]
  apply ContinuousOn.integrableOn_compact (isCompact_sphere _ _)
  intro v hv
  exact ((ck _ (sep_zero hv hx)).comp (f := fun u => u + x) (continuousAt_id.add continuousAt_const)).continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] in
theorem avg_bdd {T : Type*} [TopologicalSpace T] {C : Set T} {p : T → E}
    (hc : IsCompact C) (cp : Continuous p) (hp : ∀ t ∈ C, ‖p t‖ < r)
    (ck : ∀ z ≠ 0, ContinuousAt k z) :
    ∃ B : ℝ, ∀ v ∈ sphere (0:E) r, ∀ t ∈ C, ‖k (v + p t)‖ ≤ B := by
  have h : ContinuousOn (fun w : E × T => k (w.1 + p w.2)) (sphere (0:E) r ×ˢ C) := by
    intro w hw
    exact ((ck _ (sep_zero hw.1 (hp _ hw.2))).comp (f := fun a : E × T => a.1 + p a.2)
      (continuous_fst.add (cp.comp continuous_snd)).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_sphere _ _).prod hc).exists_bound_of_continuousOn h
  exact ⟨B, fun v hv t ht => hB (v,t) ⟨hv,ht⟩⟩

theorem avg_ct (s : ∀ᵐ v ∂μ, v ∈ sphere (0:E) r)
    (ck : ∀ z ≠ 0, ContinuousAt k z) {R : ℝ} (hR : R < r) :
    ContinuousOn (avg μ k) (closedBall 0 R) := by
  have lt (y : E) (hy : y ∈ closedBall 0 R) : ‖y‖ < r := by
    rw [mem_closedBall,dist_zero_right] at hy
    exact hy.trans_lt hR
  obtain ⟨B,hB⟩ := avg_bdd (isCompact_closedBall (0:E) R) continuous_id lt ck
  refine continuousOn_of_dominated (F := fun y v => k (v+y)) ?_ ?_ (integrable_const B) ?_
  · exact fun y hy => (avg_int s ck (lt y hy)).aestronglyMeasurable
  · exact fun y hy => s.mono fun v hv => hB v hv y hy
  · filter_upwards [s] with v hv
    intro y hy
    exact ((ck _ (sep_zero hv (lt y hy))).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt

theorem avg_diff (s : ∀ᵐ v ∂μ, v ∈ sphere (0:E) r)
    (ck : ∀ z ≠ 0, ContinuousAt k z) (cl : ∀ z ≠ 0, ContinuousAt l z) (e : E)
    (der : ∀ y : E, ∀ t : ℝ, y+t • e ≠ 0 →
      HasDerivAt (fun u : ℝ => k (y+u • e)) (l (y+t • e)) t)
    (a : ℝ) (ha : ‖x+a • e‖ < r) :
    HasDerivAt (fun u : ℝ => avg μ k (x+u • e)) (avg μ l (x+a • e)) a := by
  have cp : Continuous (fun t : ℝ => x + t • e) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 a, ‖x+t • e‖ < r :=
    cp.norm.continuousAt.eventually (gt_mem_nhds ha)
  obtain ⟨δ,hd,lt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  obtain ⟨B,hB⟩ := avg_bdd (isCompact_closedBall a δ) cp (fun t ht => lt ht) cl
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v => k (v+(x+t • e))) (F' := fun t v => l (v+(x+t • e)))
    hd ?_ (avg_int s ck ha) (avg_int s cl ha).aestronglyMeasurable ?_ (integrable_const B) ?_).2
  · exact h.mono fun t ht => (avg_int s ck ht).aestronglyMeasurable
  · exact s.mono fun v hv t ht => hB v hv t (ball_subset_closedBall ht)
  · filter_upwards [s] with v hv
    intro t ht
    simp only [← add_assoc]
    exact der _ _ (by rw [add_assoc]; exact sep_zero hv (lt (ball_subset_closedBall ht)))

theorem avg_harmonic [Nontrivial E] (s : ∀ᵐ v ∂μ, v ∈ sphere (0:E) r)
    {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) + 2*(q-1) = 0)
    (hx : ‖x‖ < r) : HarmonicAt (avg μ (NK q)) x := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨fun i => avg μ (NH q (b i)) x,?_,?_⟩
  · unfold avg
    rw [← integral_finset_sum _ (fun i _ => avg_int s (fun _ => nh_cont q (b i)) hx)]
    apply integral_eq_zero_of_ae
    filter_upwards [s] with v hv
    exact trace_zero _ (sep_zero hv hx) hq
  · intro i
    let e := b i
    refine ⟨fun t => avg μ (NG q e) (x+t • e),?_,?_⟩
    · have cp : Continuous (fun t : ℝ => ‖x + t • e‖) := by fun_prop
      have ev : ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • e‖ < r :=
        cp.continuousAt.eventually (gt_mem_nhds (by simpa using hx))
      exact ev.mono fun t ht => avg_diff s (fun _ => nk_cont q)
        (fun _ => ng_cont q e) e (fun y => nk_deriv q y e) t ht
    · simpa only [zero_smul,add_zero] using
        avg_diff (x := x) s (fun _ => ng_cont q e) (fun _ => nh_cont q e)
          e (fun y => ng_deriv q y e (b.norm_eq_one i)) 0 (by simpa using hx)
end

/-! ## Shell theorem and direct comparison results -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
   [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {μ : Measure E} {r d : ℝ}

theorem unit_law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Isotropic μ ∧ ∀ᵐ x ∂μ, ‖x‖ = 1 := by
  let B := ball (0:E) 1
  let ν : Measure E := (volume B)⁻¹ • volume.restrict B
  haveI prob : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let f := fun x : E => ‖x‖⁻¹ • x
  have mf : Measurable f := by unfold f; fun_prop
  refine ⟨ν.map f,isProbabilityMeasure_map mf.aemeasurable,?_,?_⟩
  · intro e
    have pre : e ⁻¹' B = B := by ext x; simp [B]
    have hp := e.measurePreserving.restrict_preimage (show MeasurableSet B from measurableSet_ball)
    rw [pre] at hp
    have ei : ν.map e = ν := (hp.smul_measure (volume B)⁻¹).map_eq
    rw [Measure.map_map e.continuous.measurable mf,show e ∘ f = f ∘ e by
      ext x; simp [f], ← Measure.map_map mf e.continuous.measurable,ei]
  · rw [ae_map_iff mf.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    have nz : ∀ᵐ x ∂ν, x ≠ (0:E) := by
      apply ae_iff.mpr
      simp [ν,Measure.smul_apply,Measure.restrict_apply,measurableSet_singleton]
    filter_upwards [nz] with x hx
    rw [show f x = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,
       abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

def dilate (r : ℝ) (μ : Measure E) := μ.map (fun x => r • x)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem scale_law [IsProbabilityMeasure μ] (i : Isotropic μ) (u : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hr : 0 < r) :
    IsProbabilityMeasure (dilate r μ) ∧ Isotropic (dilate r μ) ∧
    ∀ᵐ x ∂dilate r μ, ‖x‖ = r := by
  have mf : Measurable (fun x : E => r • x) := by fun_prop
  refine ⟨isProbabilityMeasure_map mf.aemeasurable,?_,?_⟩
  · intro e
    unfold dilate
    rw [Measure.map_map e.continuous.measurable mf,show e ∘ (fun x => r • x) =
      (fun x => r • x) ∘ e by ext; simp,← Measure.map_map mf e.continuous.measurable,i e]
  · rw [dilate,ae_map_iff mf.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    filter_upwards [u] with x hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hx,mul_one]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem avg_radial (i : Isotropic μ) (q : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    avg μ (NK q) x = avg μ (NK q) y := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  have hp : MeasurePreserving e μ μ := ⟨e.continuous.measurable,i e⟩
  unfold avg
  rw [← hp.integral_comp e.toHomeomorph.measurableEmbedding (fun v => NK q (v+y))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change NK q (z+x) = NK q (e z + y)
  simp [← he,← map_add,NK]

theorem inside_shell [IsProbabilityMeasure μ] (i : Isotropic μ)
    (s : ∀ᵐ x ∂μ, ‖x‖ = r) (dim : (Module.finrank ℝ E : ℝ) = d)
    {y : E} (hy : ‖y‖ < r) :
    pot μ (newton d) y = ENNReal.ofReal (r^(2-d)) := by
  let q := (2-d)/2
  have hq : (Module.finrank ℝ E : ℝ) + 2*(q-1) = 0 := by unfold q; linarith
  have onS : ∀ᵐ x ∂μ, x ∈ sphere (0:E) r := by simpa using s
  have eq := radial_constant (avg_ct onS (fun _ => nk_cont q) hy)
    (fun _ hx => avg_harmonic onS hq (hx.trans hy)) (fun _ h => avg_radial i q h)
  have nk (z : E) : NK q z = ‖z‖^(2-d) := by
    rw [NK,← Real.rpow_natCast_mul (norm_nonneg _), show (↑(2:ℕ):ℝ)*q = 2-d by unfold q; push_cast; ring]
  have origin : avg μ (NK q) 0 = r^(2-d) := by
    calc
      _ = ∫ _ : E, r^(2-d) ∂μ := by
        apply integral_congr_ae
        filter_upwards [s] with v hv
        rw [add_zero,nk,hv]
      _ = _ := by simp
  rw [← origin,← eq,avg,ofReal_integral_eq_lintegral_ofReal
    (avg_int onS (fun _ => nk_cont q) hy) (Eventually.of_forall fun v =>
      Real.rpow_nonneg (sq_nonneg _) _)]
  apply lintegral_congr_ae
  filter_upwards [onS] with v hv
  rw [newton,if_neg (sep_zero hv hy),nk]

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem swap_radii {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r s : ℝ) :
    ‖r • u + s • v‖ = ‖s • u + r • v‖ := by
  have h : ‖r • u + s • v‖^2 = ‖s • u + r • v‖^2 := by
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,hu,hv,mul_one,
      sq_abs,real_inner_smul_left,real_inner_smul_right]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem exchange_pot (u : ∀ᵐ x ∂μ, ‖x‖ = 1) {v : E} (hv : ‖v‖ = 1)
    (d r s : ℝ) :
    pot (dilate r μ) (newton d) (s • v) = pot (dilate s μ) (newton d) (r • v) := by
  have mn (z : E) : Measurable (fun x => newton d (x+z)) :=
    (newton_meas _).comp (continuous_id.add continuous_const).measurable
  unfold pot dilate
  rw [lintegral_map (mn _) (by fun_prop),lintegral_map (mn _) (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [u] with x hx
  have e := swap_radii hx hv r s
  have h : r • x + s • v = 0 ↔ s • x + r • v = 0 := by
    rw [← norm_eq_zero,e,norm_eq_zero]
  by_cases a : r • x + s • v = 0
  · simp only [newton,if_pos a,if_pos (h.mp a)]
  · simp only [newton,if_neg a,if_neg (mt h.mpr a),e]

/-- Newton's shell theorem, including interior and exterior potentials. -/
theorem newton_shell (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 2 < d) : NewtonShell E d := by
  intro r hr
  obtain ⟨μ,prob,i,u⟩ := unit_law E
  obtain ⟨prob',i',u'⟩ := scale_law i u hr
  refine ⟨dilate r μ,prob',u',?_⟩
  intro y hy
  rcases lt_or_gt_of_ne hy with lt|gt
  · rw [inside_shell i' u' dim lt,min_eq_left]
    by_cases hz : y = 0
    · simp [hz,newton]
    rw [newton,if_neg hz]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr hz) lt.le (by linarith))
  · have yp := hr.trans gt
    obtain ⟨v,hv⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 from zero_le_one)
    have sy : ‖‖y‖ • v‖ = ‖y‖ := by simp [norm_smul,hv]
    have sr : ‖r • v‖ = r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
    obtain ⟨prob'',i'',u''⟩ := scale_law i u yp
    rw [radial_pot d i' sy,exchange_pot u hv,inside_shell i'' u'' dim (sr.trans_lt gt),
      newton,if_neg (norm_pos_iff.mp yp),min_eq_right]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr gt.le (by linarith))

/-- Theorem 1(i) without any auxiliary potential-theory assumptions. -/
theorem green_domination {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    {p : ℝ} (hp : 0 < p) (lt : p < 2) (threshold : 4 ≤ (Module.finrank ℝ E : ℝ)+p)
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (ne : J ≠ K) (fin : moment p J ≠ ⊤) :
    IsLocallyFiniteMeasure (visits J) ∧ IsLocallyFiniteMeasure (visits K) ∧
      (Dom (visits J) (visits K) → moment p J < moment p K) :=
  positive_half rfl hp lt threshold (newton_shell rfl (by linarith)) hj hk ij ik ne fin

theorem mean_force_crossing {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (hd : 3 ≤ (Module.finrank ℝ E : ℝ))
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (ne : J ≠ K) (fin : moment 1 J ≠ ⊤) (eq : moment 1 J = moment 1 K)
    {f g : ℝ → ℝ} (hf : Profile volume (visits J) f) (hg : Profile volume (visits K) g)
    (df : ∀ x > 0, DifferentiableAt ℝ f x) (dg : ∀ x > 0, DifferentiableAt ℝ g x)
    (dc : ContinuousOn (deriv (f-g)) (Ioi 0))
    (lim : Tendsto (f-g) atTop (𝓝 0)) :
    (∃ x > 0, -deriv g x < -deriv f x) ∧
    (∃ x > 0, -deriv f x < -deriv g x) ∧
    (∃ x > 0, -deriv f x = -deriv g x) :=
  force_from_equal_means rfl hd (newton_shell rfl (by linarith)) hj hk ij ik ne fin eq hf hg df dg dc lim

theorem second_moment_domination {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (hd : 3 ≤ (Module.finrank ℝ E : ℝ))
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (fin : moment 2 J ≠ ⊤) (fin' : moment 2 K ≠ ⊤) (dom : Dom (visits J) (visits K)) :
    moment 2 J ≤ moment 2 K :=
  second_moment rfl hd (newton_shell rfl (by linarith)) hj hk ij ik fin fin' dom
end

/-! ## Radial order -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
section
variable {μ ν : Measure ℝ}

theorem cdf_right (hf : ∀ x, μ (Iic x) ≠ ⊤) (x : ℝ) :
    ContinuousWithinAt (fun y => (μ (Iic y)).toReal) (Ici x) x := by
  have eq : (⋂ r, ⋂ (_ : r > x), Iic r) = Iic x := by
    ext y
    simp only [mem_iInter,mem_Iic]
    constructor
    · intro h
      by_contra! lt
      obtain ⟨r,lr,rr⟩ := exists_between lt
      exact (not_le.mpr rr) (h r lr)
    · exact fun h r hr => h.trans hr.le
  have t := tendsto_measure_biInter_gt (s := Iic) (a := x)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ h => Iic_subset_Iic.mpr h) ⟨x+1,by linarith,hf _⟩
  rw [eq] at t
  exact continuousWithinAt_Ioi_iff_Ici.mp ((ENNReal.tendsto_toReal (hf x)).comp t)

theorem cdf_increment (hf : ∀ x, μ (Iic x) ≠ ⊤) {a b : ℝ} (h : a ≤ b) :
    (μ (Iic b)).toReal = (μ (Iic a)).toReal + (μ (Ioc a b)).toReal := by
  conv => lhs; rw [← Iic_union_Ioc_eq_Iic h,measure_union
    (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact ENNReal.toReal_add (hf a) (measure_ne_top_of_subset Ioc_subset_Iic_self (hf b))

theorem intervals_dominate (hf : ∀ x, μ (Iic x) ≠ ⊤) (hg : ∀ x, ν (Iic x) ≠ ⊤)
    (h : ∀ a b, a < b → μ (Ioc a b) ≤ ν (Ioc a b)) : μ ≤ ν := by
  let f := fun y => (ν (Iic y)).toReal - (μ (Iic y)).toReal
  have mono : Monotone f := by
    intro a b le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    have cmp := ENNReal.toReal_mono (measure_ne_top_of_subset Ioc_subset_Iic_self (hg b))
      (h a b lt)
    unfold f
    rw [cdf_increment hf lt.le,cdf_increment hg lt.le]
    linarith
  let F : StieltjesFunction := ⟨f,mono,fun a => (cdf_right hg a).sub (cdf_right hf a)⟩
  haveI : IsLocallyFiniteMeasure ν := ⟨fun x =>
    ⟨Iic (x+1),Iic_mem_nhds (by linarith),lt_top_iff_ne_top.mpr (hg _)⟩⟩
  have eq : ν = μ + F.measure := by
    apply Measure.ext_of_Ioc
    intro a b lt
    rw [Measure.add_apply,F.measure_Ioc]
    change ν (Ioc a b) = μ (Ioc a b) + ENNReal.ofReal (f b - f a)
    have calc' : f b - f a = (ν (Ioc a b)).toReal - (μ (Ioc a b)).toReal := by
      unfold f
      rw [cdf_increment hf lt.le,cdf_increment hg lt.le]
      ring
    rw [calc',ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top_of_subset Ioc_subset_Iic_self (hg b)),
      ENNReal.ofReal_toReal (measure_ne_top_of_subset Ioc_subset_Iic_self (hf b)),
      add_tsub_cancel_of_le (h a b lt)]
  rw [eq]
  exact Measure.le_iff.mpr fun s _ => by rw [Measure.add_apply]; exact le_add_right le_rfl
end

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ ν : Measure E}

def annulus (E : Type*) [NormedAddCommGroup E] (a b : ℝ) := {x : E | a < ‖x‖ ∧ ‖x‖ ≤ b}

omit [Nontrivial E] in
theorem radial_finite [IsLocallyFiniteMeasure μ] (b : ℝ) :
    (μ.map (fun x => ‖x‖)) (Iic b) ≠ ⊤ := by
  rw [Measure.map_apply measurable_norm measurableSet_Iic]
  simpa [show ((fun x : E => ‖x‖) ⁻¹' Iic b) = closedBall 0 b by ext; simp] using
    (isCompact_closedBall (0:E) b).measure_lt_top (μ := μ) |>.ne

omit [Nontrivial E] in
theorem norm_domination [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (atom : μ {0} = ν {0})
    (h : ∀ a b, 0 ≤ a → a < b → μ (annulus E a b) ≤ ν (annulus E a b)) :
    μ.map (fun x => ‖x‖) ≤ ν.map (fun x => ‖x‖) := by
  apply intervals_dominate radial_finite radial_finite
  intro a b hab
  rw [Measure.map_apply measurable_norm measurableSet_Ioc,
    Measure.map_apply measurable_norm measurableSet_Ioc]
  change μ (annulus E a b) ≤ ν (annulus E a b)
  by_cases ha : 0 ≤ a
  · exact h _ _ ha hab
  by_cases hb : b < 0
  · have emp : annulus E a b = ∅ := by
      ext x
      exact iff_of_false (fun hx => (not_le.mpr hb) ((norm_nonneg x).trans hx.2)) (by simp)
    simp [emp]
  have spl : annulus E a b = {0} ∪ annulus E 0 b := by
    ext x
    by_cases hz : x = 0
    · simp [annulus,hz,not_le.mp ha,not_lt.mp hb]
    have xp := norm_pos_iff.mpr hz
    simp [annulus,hz,xp,(not_le.mp ha).trans xp]
  have dis : Disjoint {(0:E)} (annulus E 0 b) := by simp [annulus]
  have ms : MeasurableSet (annulus E 0 b) := measurable_norm measurableSet_Ioc
  rw [spl,measure_union dis ms,measure_union dis ms,atom]
  apply add_le_add le_rfl
  rcases (not_lt.mp hb).eq_or_lt with e|l
  · rw [← e,show annulus E 0 0 = ∅ by ext x; simp [annulus]]; simp
  exact h _ _ le_rfl l
end

/-! ## Opposite shell inequalities -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ ν : Measure E}

omit [Nontrivial E] in
theorem ball_meas (μ : Measure E) [SFinite μ] (r : ℝ) :
    Measurable (fun y => μ (ball y r)) := by
  have h : Measurable (fun p : E × E => if dist p.2 p.1 < r then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have eq (y : E) : μ (ball y r) = ∫⁻ x, if dist x y < r then (1:ℝ≥0∞) else 0 ∂μ := by
    simpa [Set.indicator,mem_ball] using
      (lintegral_indicator_const (μ := μ) (s := ball y r) measurableSet_ball (1:ℝ≥0∞)).symm
  simp_rw [eq]
  exact h.lintegral_prod_right

omit [Nontrivial E] in
theorem ball_swap (μ ν : Measure E) [SFinite μ] [SFinite ν] (r : ℝ) :
    (∫⁻ y, μ (ball y r) ∂ν) = ∫⁻ x, ν (ball x r) ∂μ := by
  let S := {p : E × E | dist p.2 p.1 < r}
  have ms : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have t := (Measure.prod_apply (μ := ν) (ν := μ) ms).symm.trans
    (Measure.prod_apply_symm (μ := ν) (ν := μ) ms)
  simpa [S,ball,preimage,dist_comm] using t

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem iso_ball (i : Isotropic μ) {x y : E} (h : ‖x‖ = ‖y‖) (r : ℝ) :
    μ (ball y r) = μ (ball x r) := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  have t : e ⁻¹' ball y r = ball x r := by
    ext z
    simp only [mem_preimage,mem_ball,← he,e.isometry.dist_eq]
  exact (congrArg (fun m : Measure E => m (ball y r)) (i e).symm).trans
    ((Measure.map_apply e.continuous.measurable measurableSet_ball).trans (congrArg μ t))

theorem ball_dom [SFinite μ] [SFinite ν] (im : Isotropic μ) (in' : Isotropic ν)
    (h : μ.map (fun x => ‖x‖) ≤ ν.map (fun x => ‖x‖))
    (x : E) (r : ℝ) : μ (ball x r) ≤ ν (ball x r) := by
  by_cases hx : x = 0
  · subst x
    have t := h (Iio r)
    rw [Measure.map_apply measurable_norm measurableSet_Iio,Measure.map_apply measurable_norm measurableSet_Iio] at t
    simpa [show ((fun x : E => ‖x‖) ⁻¹' Iio r) = ball 0 r by ext; simp] using t
  obtain ⟨ρ,hp,i,u⟩ := unit_law E
  obtain ⟨hq,j,s⟩ := scale_law i u (norm_pos_iff.mpr hx)
  let σ := dilate ‖x‖ ρ
  obtain ⟨v,hv⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
  let f := fun a : ℝ => σ (ball (a • v) r)
  have mf : Measurable f := (ball_meas σ r).comp (by fun_prop : Measurable (fun a : ℝ => a • v))
  have eq (G : Measure E) [SFinite G] (ig : Isotropic G) :
      G (ball x r) = ∫⁻ a, f a ∂G.map (fun z => ‖z‖) := by
    rw [lintegral_map mf measurable_norm]
    calc
      _ = ∫⁻ _ : E, G (ball x r) ∂σ := by simp [σ]
      _ = ∫⁻ y, G (ball y r) ∂σ := lintegral_congr_ae (s.mono fun y hy => iso_ball ig hy r)
      _ = _ := by
        rw [ball_swap]
        exact lintegral_congr fun z => iso_ball j (by simp [norm_smul,hv]) r
  rw [eq μ im,eq ν in']
  exact lintegral_mono' h le_rfl

omit [Nontrivial E] in
theorem all_balls_dominate [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ x r, μ (ball x r) ≤ ν (ball x r)) : μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s ms
  rw [ms.measure_eq_iSup_isCompact μ, s.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun ks => iSup_le fun kc =>
    le_iInf fun U => le_iInf fun su => le_iInf fun ou => ?_
  obtain ⟨δ,hd,hu⟩ := kc.exists_thickening_subset_open ou (ks.trans su)
  let r := δ/2
  have rp : 0 < r := half_pos hd
  let V := thickening r K
  let m : Measure E := volume.restrict V
  let c := volume (ball (0:E) r)
  have cpos : c ≠ 0 := (measure_ball_pos volume 0 rp).ne'
  have cfin : c ≠ ⊤ := measure_ball_lt_top.ne
  apply (ENNReal.mul_le_mul_left cpos cfin).mp
  calc
    _ = ∫⁻ x, K.indicator (fun _ => c) x ∂μ := (lintegral_indicator_const kc.measurableSet c).symm
    _ ≤ ∫⁻ x, m (ball x r) ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have sub : ball x r ⊆ V := fun y hy => mem_thickening_iff.mpr ⟨x,hx,hy⟩
        simp [m,Measure.restrict_apply,measurableSet_ball,inter_eq_left.mpr sub,
          Measure.addHaar_ball_center,c]
      · simp [hx]
    _ = ∫⁻ x, μ (ball x r) ∂m := ball_swap m μ r
    _ ≤ ∫⁻ x, ν (ball x r) ∂m := lintegral_mono fun x => h x r
    _ = ∫⁻ x, m (ball x r) ∂ν := ball_swap ν m r
    _ ≤ ∫⁻ x, U.indicator (fun _ => c) x ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (Measure.restrict_le_self (μ := volume) (s := V) (ball x r)).trans
          (Measure.addHaar_ball_center volume x r).le
      · rw [indicator_of_not_mem hx]
        have dis : ball x r ∩ V = ∅ := by
          ext y
          refine iff_of_false (fun hy => hx (hu ?_)) (by simp)
          rw [show δ = r+r by unfold r; ring]
          exact thickening_thickening_subset r r K
            (mem_thickening_iff.mpr ⟨y,hy.2,by rw [dist_comm]; exact hy.1⟩)
        simp [m,Measure.restrict_apply,measurableSet_ball,dis]
    _ = _ := lintegral_indicator_const ou.measurableSet c

omit [Nontrivial E] in
theorem visits_iso {J : Measure E} [IsProbabilityMeasure J] (i : Isotropic J) :
    Isotropic (visits J) := by
  intro e
  unfold visits
  rw [Measure.map_sum e.continuous.measurable.aemeasurable]
  simp_rw [fun n => iso_steps i n e]

theorem visits_atom {J : Measure E} [IsProbabilityMeasure J] (hj : J ≪ volume) :
    visits J {0} = 1 := by
  unfold visits
  rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single 0]
  · simp [steps]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact ac_steps hj n (measure_singleton _)

def MoreVisits (μ ν : Measure E) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ν (annulus E a b) < μ (annulus E a b)

theorem more_visits [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (im : Isotropic μ) (iv : Isotropic ν) (eq : μ {0} = ν {0}) (ne : ¬ μ ≤ ν) :
    MoreVisits μ ν := by
  by_contra h
  unfold MoreVisits at h
  push_neg at h
  exact ne (all_balls_dominate (ball_dom im iv (norm_domination eq h)))

theorem opposite_shells {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]
    (hd : 3 ≤ (Module.finrank ℝ E : ℝ))
    (hj : J ≪ volume) (hk : K ≪ volume) (ij : Isotropic J) (ik : Isotropic K)
    (ne : J ≠ K) (fin : moment 1 J ≠ ⊤) (eq : moment 1 J = moment 1 K) :
    MoreVisits (visits J) (visits K) ∧ MoreVisits (visits K) (visits J) := by
  obtain ⟨fj,fk,jk⟩ := green_domination one_pos (by norm_num) (by linarith) hj hk ij ik ne fin
  have kj := (green_domination one_pos (by norm_num) (by linarith) hk hj ik ij ne.symm
    (show moment 1 K ≠ ⊤ by rwa [← eq])).2.2
  have e := (visits_atom hj).trans (visits_atom hk).symm
  exact ⟨more_visits (visits_iso ij) (visits_iso ik) e
      (fun h => eq.symm.not_lt (kj fun s _ _ => h s)),
    more_visits (visits_iso ik) (visits_iso ij) e.symm
      (fun h => eq.not_lt (jk fun s _ _ => h s))⟩
end

/-! ## Exact shifts by renewal -/

section
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {J K h : Measure E}

theorem conv_le {A B : Measure E} (L : Measure E) [SFinite A] [SFinite B]
    (le : A ≤ B) : L ∗ A ≤ L ∗ B := by
  apply Measure.le_iff.mpr
  intro s ms
  rw [Measure.conv,Measure.conv,Measure.map_apply measurable_add ms,Measure.map_apply measurable_add ms,
    Measure.prod_apply (measurable_add ms),Measure.prod_apply (measurable_add ms)]
  exact lintegral_mono fun _ => le _

theorem conv_le' {A B : Measure E} (L : Measure E) [SFinite L] [SFinite A] [SFinite B]
    (le : A ≤ B) : A ∗ L ≤ B ∗ L := by
  rw [Measure.conv_comm A,Measure.conv_comm B]
  exact conv_le L le

theorem conv_sum (J : Measure E) [SFinite J] (f : ℕ → Measure E) [∀ n, SFinite (f n)] :
    J ∗ Measure.sum f = Measure.sum (fun n => J ∗ f n) := by
  unfold Measure.conv
  rw [Measure.prod_sum_right,Measure.map_sum measurable_add.aemeasurable]

theorem conv_mass (A B : Measure E) [SFinite B] : (A ∗ B) univ = A univ * B univ := by
  rw [Measure.conv,Measure.map_apply measurable_add MeasurableSet.univ,preimage_univ,
    Measure.prod_apply MeasurableSet.univ]; simp [mul_comm]

variable [IsProbabilityMeasure J] [IsProbabilityMeasure K] [IsFiniteMeasure h]

theorem minimal {M : Measure E} [SFinite M] (eq : M = Measure.dirac 0 + J ∗ M) :
    visits J ≤ M := by
  let P := fun n : ℕ => ∑ i ∈ Finset.range n, steps J i
  have recu (n : ℕ) : P (n+1) = Measure.dirac 0 + J ∗ P n := by
    induction n with
    | zero => simp [P,steps]
    | succ n ih =>
      have add (i : ℕ) : P (i+1) = P i + steps J i := Finset.sum_range_succ _ _
      rw [add (n+1),steps]; conv => lhs; rw [ih]
      rw [add n,Measure.conv_add,add_assoc]
  have le (n : ℕ) : P n ≤ M := by
    induction n with
    | zero => simp [P]; exact fun s => by simp
    | succ n ih =>
      rw [recu]
      exact (add_le_add (le_refl _) (conv_le J ih)).trans eq.ge
  apply Measure.le_iff.mpr
  intro s ms
  rw [visits,Measure.sum_apply _ ms, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  simpa [P,Measure.finset_sum_apply] using le n s

theorem visit_step (J : Measure E) [IsProbabilityMeasure J] :
    J ≤ visits J := by
  intro s
  rw [visits,Measure.sum_apply_of_countable]
  simpa [steps] using (ENNReal.le_tsum (f := fun n => steps J n s) 1)

theorem renewal_mul (A : Measure E) [SFinite A] :
    A ∗ visits J = A + (A ∗ J) ∗ visits J := by
  haveI : SFinite (visits J) := by unfold visits; infer_instance
  calc
    _ = A ∗ (Measure.dirac 0 + J ∗ visits J) := congrArg (fun m => A ∗ m) (renewal J)
    _ = _ := by rw [Measure.conv_add,Measure.conv_dirac_zero,Measure.conv_assoc]

/-- An unsigned expression for the desired perturbation. -/
def Perturb (J K h : Measure E) := K + J ∗ h + K ∗ h = J + h + (K ∗ J) ∗ h

theorem cancelable [SigmaFinite (visits J)] {A : Measure E} [IsFiniteMeasure A]
    (hA : A ≤ J) : SigmaFinite (A ∗ visits J) := by
  apply Measure.sigmaFinite_of_le (visits J)
  exact (conv_le' (visits J) hA).trans
    ((Measure.le_add_left (le_refl _)).trans (renewal J).ge)

theorem perturb_renewal [SigmaFinite (visits J)] (eq : Perturb J K h)
    (a : J ∗ h ≤ J) (b : (K ∗ J) ∗ h ≤ J) :
    visits J + h = Measure.dirac 0 + K ∗ (visits J + h) := by
  haveI := cancelable a
  haveI := cancelable b
  have e := congrArg (fun A => A ∗ visits J) eq
  simp only [Measure.add_conv] at e
  have t : h ∗ visits J = h + (J ∗ h) ∗ visits J := by
    rw [renewal_mul h,Measure.conv_comm h J]
  have u : (K ∗ h) ∗ visits J = K ∗ h + ((K ∗ J) ∗ h) ∗ visits J := by
    rw [renewal_mul (K ∗ h),Measure.conv_assoc K h J,Measure.conv_comm h J,← Measure.conv_assoc K J h]
  rw [u,t] at e
  have z : K ∗ visits J + K ∗ h = J ∗ visits J + h := by
    apply (Measure.add_left_inj ((J ∗ h) ∗ visits J) _ _).mp
    apply (Measure.add_left_inj (((K ∗ J) ∗ h) ∗ visits J) _ _).mp
    exact (show _ = K ∗ visits J + (J ∗ h) ∗ visits J +
      (K ∗ h + ((K ∗ J) ∗ h) ∗ visits J) by ac_rfl).trans (e.trans (by ac_rfl))
  rw [Measure.conv_add,z,← add_assoc,← renewal]

theorem perturb_reverse [SigmaFinite (visits K)] (eq : Perturb J K h)
    (a : K ∗ h ≤ K) (b : (K ∗ J) ∗ h ≤ K) (hk : h ≤ K) :
    visits J + h ≤ visits K := by
  haveI := cancelable a
  haveI := cancelable b
  have e := congrArg (fun A => A ∗ visits K) eq
  simp only [Measure.add_conv] at e
  have t : h ∗ visits K = h + (K ∗ h) ∗ visits K := by
    rw [renewal_mul h,Measure.conv_comm h K]
  have u : (J ∗ h) ∗ visits K = J ∗ h + ((K ∗ J) ∗ h) ∗ visits K := by
    rw [renewal_mul (J ∗ h),Measure.conv_comm (J ∗ h) K,← Measure.conv_assoc K J h]
  rw [u,t] at e
  have z : K ∗ visits K + J ∗ h = J ∗ visits K + h := by
    apply (Measure.add_left_inj ((K ∗ h) ∗ visits K) _ _).mp
    apply (Measure.add_left_inj (((K ∗ J) ∗ h) ∗ visits K) _ _).mp
    exact (show _ = K ∗ visits K + (J ∗ h + ((K ∗ J) ∗ h) ∗ visits K) +
      (K ∗ h) ∗ visits K by ac_rfl).trans (e.trans (by ac_rfl))
  let M := visits K - h
  have hm : M + h = visits K := Measure.sub_add_cancel_of_le (hk.trans (visit_step K))
  haveI : SigmaFinite M := Measure.sigmaFinite_of_le (visits K)
    (show M ≤ visits K from (Measure.le_add_right (le_refl M)).trans hm.le)
  have fixM : M = Measure.dirac 0 + J ∗ M := by
    apply (Measure.add_left_inj h _ _).mp
    apply (Measure.add_left_inj (J ∗ h) _ _).mp
    calc
      _ = Measure.dirac 0 + (K ∗ visits K + J ∗ h) := by rw [hm,← add_assoc,← renewal]
      _ = _ := by rw [z,← hm,Measure.conv_add]; ac_rfl
  exact (add_le_add (minimal fixM) (le_refl h)).trans hm.le

/-- The exact Green shift, derived directly from the renewal equations. -/
theorem exact_shift [SigmaFinite (visits J)] (eq : Perturb J K h)
    (a : J ∗ h ≤ J) (b : (K ∗ J) ∗ h ≤ J)
    (c : K ∗ h ≤ K) (e : (K ∗ J) ∗ h ≤ K) (hk : h ≤ K) :
    visits K = visits J + h := by
  have le := minimal (perturb_renewal eq a b)
  haveI := Measure.sigmaFinite_of_le (visits J + h) le
  exact le_antisymm le (perturb_reverse eq c e hk)
end

/-! ## Construction by positive series -/

section
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {J K h A B C D : Measure E}

/-- Positive and negative terms are kept separate throughout. -/
def parts (A B C D : Measure E) : ℕ → Measure E × Measure E
  | 0 => (C,D)
  | n+1 => let w := parts A B C D n
           (A ∗ w.1 + B ∗ w.2,A ∗ w.2 + B ∗ w.1)

def posTerms (A B C D : Measure E) := fun n => (parts A B C D n).1
def negTerms (A B C D : Measure E) := fun n => (parts A B C D n).2

variable [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure C] [IsFiniteMeasure D]

omit [MeasurableAdd₂ E] in
theorem parts_finite (n : ℕ) :
    IsFiniteMeasure (posTerms A B C D n) ∧ IsFiniteMeasure (negTerms A B C D n) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (IsFiniteMeasure C),inferInstanceAs (IsFiniteMeasure D)⟩
  | succ n ih =>
    letI := ih.1
    letI := ih.2
    change IsFiniteMeasure (A ∗ posTerms A B C D n + B ∗ negTerms A B C D n) ∧
      IsFiniteMeasure (A ∗ negTerms A B C D n + B ∗ posTerms A B C D n)
    constructor <;> infer_instance

omit [AddCommMonoid E] [MeasurableAdd₂ E] in
theorem sum_split (u : ℕ → Measure E) :
    Measure.sum u = u 0 + Measure.sum (fun n => u (n+1)) := by
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.add_apply, Measure.sum_apply _ hs,
    tsum_eq_zero_add' ENNReal.summable]

theorem parts_rec :
    let P := Measure.sum (posTerms A B C D)
    let N := Measure.sum (negTerms A B C D)
    P = C + (A ∗ P + B ∗ N) ∧ N = D + (A ∗ N + B ∗ P) := by
  haveI : ∀ n, IsFiniteMeasure (posTerms A B C D n) := fun n => (parts_finite n).1
  haveI : ∀ n, IsFiniteMeasure (negTerms A B C D n) := fun n => (parts_finite n).2
  dsimp only
  constructor
  · rw [conv_sum,conv_sum,Measure.sum_add_sum]
    exact sum_split _
  · rw [conv_sum,conv_sum,Measure.sum_add_sum]
    exact sum_split _

theorem iter_bound (u : ℕ → Measure E) [∀ n, IsFiniteMeasure (u n)]
    (recU : ∀ n, u (n+1) = A ∗ u n) [IsFiniteMeasure J]
    (small : u 0 + A ∗ J ≤ J) : Measure.sum u ≤ J := by
  let F := fun n => ∑ i ∈ Finset.range n, u i
  have recF (n : ℕ) : F (n+1) = u 0 + A ∗ F n := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      have add (i : ℕ) : F (i+1) = F i + u i := Finset.sum_range_succ _ _
      rw [add (n+1), recU]
      conv => lhs; rw [ih]
      rw [add n,Measure.conv_add,add_assoc]
  have le (n : ℕ) : F n ≤ J := by
    induction n with
    | zero => simp [F]; exact fun _ => by simp
    | succ n ih => rw [recF]; exact (add_le_add le_rfl (conv_le A ih)).trans small
  intro s
  rw [Measure.sum_apply_of_countable,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => by simpa [F,Measure.finset_sum_apply] using le n s

theorem parts_bound [IsFiniteMeasure J]
    (small : (C+D)+(C+D)+(A+B) ∗ J ≤ J) :
    let S := Measure.sum (posTerms A B C D) + Measure.sum (negTerms A B C D)
    S + S ≤ J := by
  haveI : ∀ n, IsFiniteMeasure (posTerms A B C D n) := fun n => (parts_finite n).1
  haveI : ∀ n, IsFiniteMeasure (negTerms A B C D n) := fun n => (parts_finite n).2
  let W := fun n => posTerms A B C D n + negTerms A B C D n
  have recW (n : ℕ) : W (n+1) = (A+B) ∗ W n := by
    change A ∗ posTerms A B C D n + B ∗ negTerms A B C D n +
      (A ∗ negTerms A B C D n + B ∗ posTerms A B C D n) =
      (A+B) ∗ (posTerms A B C D n + negTerms A B C D n)
    rw [Measure.add_conv,Measure.conv_add,Measure.conv_add]; ac_rfl
  dsimp only
  rw [Measure.sum_add_sum,Measure.sum_add_sum]
  exact iter_bound (A := A+B) (fun n => W n + W n)
    (fun n => by dsimp only; rw [recW,Measure.conv_add (A+B) (W n) (W n)]) small

theorem parts_mass (he : C univ = D univ) :
    (Measure.sum (posTerms A B C D)) univ = (Measure.sum (negTerms A B C D)) univ := by
  rw [Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  apply tsum_congr
  intro n
  induction n with
  | zero => exact he
  | succ n ih =>
    haveI := (parts_finite (A := A) (B := B) (C := C) (D := D) n).1
    haveI := (parts_finite (A := A) (B := B) (C := C) (D := D) n).2
    change (A ∗ posTerms A B C D n + B ∗ negTerms A B C D n) univ =
      (A ∗ negTerms A B C D n + B ∗ posTerms A B C D n) univ
    simp only [Measure.add_apply,conv_mass,ih]

variable [IsProbabilityMeasure J] [IsFiniteMeasure h]
def SmallChange (J h : Measure E) : Prop :=
  let A := J ∗ h
  let C := (h + A ∗ J) + (A + A)
  C + C + (A+h) ∗ J ≤ J

def newLaw (J h : Measure E) : Measure E :=
  let A := J ∗ h
  J + Measure.sum (posTerms A h (h + A ∗ J) (A + A)) -
      Measure.sum (negTerms A h (h + A ∗ J) (A + A))

theorem algebra_shift {P N : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure N]
    [IsFiniteMeasure K]
    (ek : K+N = J+P)
    (ep : P = (h + (J ∗ h) ∗ J) + ((J ∗ h) ∗ P + h ∗ N))
    (en : N = (J ∗ h + J ∗ h) + ((J ∗ h) ∗ N + h ∗ P)) :
    Perturb J K h := by
  unfold Perturb
  rw [Measure.conv_assoc K J h,Measure.conv_comm K (J ∗ h),Measure.conv_comm K h]
  apply (Measure.add_left_inj (N + h ∗ N + (J ∗ h) ∗ N) _ _).mp
  calc
    _ = (K+N) + J ∗ h + (h ∗ (K+N)) + (J ∗ h) ∗ N := by rw [Measure.conv_add]; ac_rfl
    _ = J+P + ((J ∗ h + J ∗ h) + ((J ∗ h) ∗ N + h ∗ P)) := by
      rw [ek,Measure.conv_add,Measure.conv_comm h J]; ac_rfl
    _ = J+P+N := by rw [← en]
    _ = J + h + (J ∗ h) ∗ (J+P) + (N+h ∗ N) := by
      rw [Measure.conv_add]; conv => lhs; rw [ep]
      ac_rfl
    _ = _ := by rw [← ek,Measure.conv_add]; ac_rfl

theorem construct_law (sm : SmallChange J h) :
    let K := newLaw J h
    IsProbabilityMeasure K ∧ K ≤ J+J ∧ J ≤ K+K ∧ Perturb J K h ∧
    J ∗ h ≤ J ∧ (K ∗ J) ∗ h ≤ J ∧ K ∗ h ≤ K ∧ (K ∗ J) ∗ h ≤ K ∧ h ≤ K := by
  let A := J ∗ h
  let C := h + A ∗ J
  let D := A+A
  let P := Measure.sum (posTerms A h C D)
  let N := Measure.sum (negTerms A h C D)
  let S := P+N
  let K := newLaw J h
  have bound : S+S ≤ J := parts_bound (A := A) (B := h) (C := C) (D := D) sm
  have sj : S ≤ J := (Measure.le_add_right le_rfl).trans bound
  have ps : P ≤ S := Measure.le_add_right le_rfl
  have ns : N ≤ S := Measure.le_add_left le_rfl
  haveI := isFiniteMeasure_of_le J (ps.trans sj)
  haveI := isFiniteMeasure_of_le J (ns.trans sj)
  have ek : K + N = J+P :=
    Measure.sub_add_cancel_of_le ((ns.trans sj).trans (Measure.le_add_right le_rfl))
  have kP : K ≤ J+P := (Measure.le_add_right le_rfl).trans ek.le
  haveI := isFiniteMeasure_of_le (J+P) kP
  have sk : S ≤ K := by
    apply Measure.le_of_add_le_add_left (μ := N)
    rw [add_comm N K,ek]
    exact ((add_le_add ns le_rfl).trans bound).trans (Measure.le_add_right le_rfl)
  have mass : P univ = N univ := by
    apply parts_mass
    simp [C,D,A,conv_mass]
  have prob : IsProbabilityMeasure K := by
    constructor
    apply (ENNReal.add_left_inj (measure_ne_top N univ)).mp
    have e := congrArg (fun M : Measure E => M univ) ek
    simpa only [Measure.add_apply,mass,measure_univ] using e
  obtain ⟨ep,en⟩ := parts_rec (A := A) (B := h) (C := C) (D := D)
  change P = C + (A ∗ P + h ∗ N) at ep
  change N = D + (A ∗ N + h ∗ P) at en
  have pc : C ≤ P := (Measure.le_add_right le_rfl).trans ep.ge
  have an : A ≤ N := (Measure.le_add_right (le_refl A)).trans
    ((Measure.le_add_right (le_refl D)).trans en.ge)
  have ak : (K ∗ J) ∗ h ≤ P := by
    rw [Measure.conv_assoc,Measure.conv_comm K]
    apply (conv_le A kP).trans
    rw [Measure.conv_add]
    exact (add_le_add (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl)).trans ep.ge
  have kh : K ∗ h ≤ N := by
    rw [Measure.conv_comm K]
    apply (conv_le h kP).trans
    rw [Measure.conv_add,Measure.conv_comm h J]
    exact (add_le_add (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)).trans en.ge
  refine ⟨prob,kP.trans (add_le_add le_rfl (ps.trans sj)),?_,algebra_shift ek ep en,
    an.trans (ns.trans sj),ak.trans (ps.trans sj),kh.trans (ns.trans sk),ak.trans (ps.trans sk),
    (Measure.le_add_right le_rfl).trans (pc.trans (ps.trans sk))⟩
  exact (Measure.le_add_right (le_refl J)).trans (ek.ge.trans (add_le_add le_rfl (ns.trans sk)))
end

/-! ## Uniform perturbation bounds -/

section
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {E : Type*} [MeasurableSpace E] {J A B h : Measure E}
def Controlled (A J : Measure E) := ∃ c : ℝ, 0 < c ∧ A ≤ ENNReal.ofReal c • J

theorem scaled_fin {c : ℝ≥0∞} (hc : c ≠ ⊤) (J : Measure E) [IsFiniteMeasure J] :
    IsFiniteMeasure (c • J) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top _ _)

theorem smul_mono (c : ℝ≥0∞) (h : A ≤ B) : c • A ≤ c • B :=
  fun s => by simp only [Measure.smul_apply,smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h s) (zero_le _)

theorem Controlled.add (a : Controlled A J) (b : Controlled B J) : Controlled (A+B) J := by
  obtain ⟨c,hc,ac⟩ := a
  obtain ⟨d,hd,bd⟩ := b
  refine ⟨c+d,by positivity,?_⟩
  rw [ENNReal.ofReal_add hc.le hd.le,add_smul]
  exact add_le_add ac bd

theorem Controlled.trans (a : Controlled A B) (b : Controlled B J) : Controlled A J := by
  obtain ⟨c,hc,ac⟩ := a
  obtain ⟨d,hd,bd⟩ := b
  refine ⟨c*d,by positivity,?_⟩
  rw [ENNReal.ofReal_mul hc.le,mul_smul]
  exact ac.trans (smul_mono _ bd)

variable [AddCommMonoid E] [MeasurableAdd₂ E]

theorem scale_conv (c : ℝ≥0∞) (A B : Measure E) [SFinite B] :
    (c • A) ∗ B = c • (A ∗ B) := by
  ext s ms
  simp only [Measure.conv,Measure.smul_apply,
    Measure.map_apply measurable_add ms,Measure.prod_apply (measurable_add ms),lintegral_smul_measure]

theorem Controlled.conv [IsFiniteMeasure J] [IsFiniteMeasure A]
    (a : Controlled A J) (b : Controlled (J ∗ J) J) : Controlled (A ∗ J) J := by
  apply Controlled.trans _ b
  obtain ⟨c,hc,ac⟩ := a
  haveI := scaled_fin (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top J
  exact ⟨c,hc,(conv_le' J ac).trans (scale_conv _ _ _).le⟩

def cost (J h : Measure E) :=
  let A := h ∗ J
  let C := (h + A ∗ J) + (A + A)
  C + C + (A+h) ∗ J

theorem cost_control [IsFiniteMeasure J] [IsFiniteMeasure h]
    (a : Controlled h J) (b : Controlled (J ∗ J) J) : Controlled (cost J h) J := by
  have d := a.conv b
  have c := (a.add (d.conv b)).add (d.add d)
  exact (c.add c).add ((d.add a).conv b)

theorem cost_scale [IsFiniteMeasure J] (c : ℝ≥0∞) (h : Measure E) :
    cost J (c • h) = c • cost J h := by
  unfold cost
  simp only [← smul_add,scale_conv]

theorem cost_mono [IsFiniteMeasure J] [IsFiniteMeasure A] [IsFiniteMeasure B]
    (h : A ≤ B) : cost J A ≤ cost J B := by
  have a := conv_le' J h
  have c := add_le_add (add_le_add h (conv_le' J a)) (add_le_add a a)
  exact add_le_add (add_le_add c c) (conv_le' J (add_le_add a h))

theorem small_uniform [IsFiniteMeasure J] [IsFiniteMeasure h]
    (a : Controlled h J) (b : Controlled (J ∗ J) J) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ M : Measure E, IsFiniteMeasure M →
      M ≤ ENNReal.ofReal t • h → SmallChange J M := by
  obtain ⟨c,hc,le⟩ := cost_control a b
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hc)] with t ht
  intro M hm sub
  haveI := scaled_fin (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top h
  unfold SmallChange
  rw [Measure.conv_comm J M]
  apply (cost_mono (J := J) sub).trans
  rw [cost_scale]
  apply (smul_mono _ le).trans
  rw [← mul_smul,← ENNReal.ofReal_mul ht.1.le]
  intro s
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left (zero_le _) (ENNReal.ofReal_le_one.mpr ((lt_div_iff₀ hc).mp ht.2).le)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [FiniteDimensional ℝ V] {P Q A B C D : Measure V}
omit [FiniteDimensional ℝ V] in
theorem Isotropic.add (a : Isotropic P) (b : Isotropic Q) : Isotropic (P+Q) := by
  intro e
  rw [Measure.map_add _ _ e.continuous.measurable,a e,b e]

theorem Isotropic.conv [SFinite P] [SFinite Q] (a : Isotropic P) (b : Isotropic Q) :
    Isotropic (P ∗ Q) := by
  intro e
  have me := e.continuous.measurable
  calc
    _ = (P.map e) ∗ (Q.map e) := by
      unfold Measure.conv
      rw [Measure.map_map me measurable_add,Measure.map_prod_map _ _ me me,
        Measure.map_map measurable_add (me.prodMap me)]
      congr 1
      funext x
      simp [Function.comp]
    _ = _ := by rw [a e,b e]

omit [FiniteDimensional ℝ V] in
theorem Isotropic.sum {u : ℕ → Measure V} (i : ∀ n, Isotropic (u n)) :
    Isotropic (Measure.sum u) := by
  intro e
  rw [Measure.map_sum e.continuous.measurable.aemeasurable]
  simp_rw [fun n => i n e]

theorem iso_parts [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure C] [IsFiniteMeasure D]
    (a : Isotropic A) (b : Isotropic B) (c : Isotropic C) (d : Isotropic D) (n : ℕ) :
    Isotropic (posTerms A B C D n) ∧ Isotropic (negTerms A B C D n) := by
  induction n with
  | zero => exact ⟨c,d⟩
  | succ n ih =>
    haveI := (parts_finite (A := A) (B := B) (C := C) (D := D) n).1
    haveI := (parts_finite (A := A) (B := B) (C := C) (D := D) n).2
    change Isotropic (A ∗ posTerms A B C D n + B ∗ negTerms A B C D n) ∧
      Isotropic (A ∗ negTerms A B C D n + B ∗ posTerms A B C D n)
    exact ⟨(a.conv ih.1).add (b.conv ih.2),(a.conv ih.2).add (b.conv ih.1)⟩

theorem iso_change [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (a : Isotropic P) (b : Isotropic Q) (sm : SmallChange P Q) : Isotropic (newLaw P Q) := by
  let A := P ∗ Q
  let C := Q + A ∗ P
  let D := A+A
  let U := Measure.sum (posTerms A Q C D)
  let W := Measure.sum (negTerms A Q C D)
  have le : (U+W)+(U+W) ≤ P := parts_bound (A := A) (B := Q) (C := C) (D := D) sm
  have wp : W ≤ P := (Measure.le_add_left (le_refl W)).trans
    ((Measure.le_add_right (le_refl (U+W))).trans le)
  haveI := isFiniteMeasure_of_le P wp
  have ii := a.conv b
  have ip := iso_parts ii b (b.add (ii.conv a)) (ii.add ii)
  have iu : Isotropic U := Isotropic.sum (fun n => (ip n).1)
  have iw : Isotropic W := Isotropic.sum (fun n => (ip n).2)
  have eq : newLaw P Q + W = P + U := Measure.sub_add_cancel_of_le
    (wp.trans (Measure.le_add_right le_rfl))
  intro e
  have he := congrArg (fun M : Measure V => M.map e) eq
  dsimp only at he
  rw [Measure.map_add _ _ e.continuous.measurable, iw e,(a.add iu) e,← eq] at he
  exact (Measure.add_left_inj W _ _).mp he

theorem shift_law [IsProbabilityMeasure P] [IsFiniteMeasure Q] [IsLocallyFiniteMeasure (visits P)]
    {p : ℝ} (ac : P ≪ volume) (a : Isotropic P) (b : Isotropic Q)
    (fin : moment p P ≠ ⊤) (sm : SmallChange P Q) :
    let K := newLaw P Q
    IsProbabilityMeasure K ∧ K ≪ volume ∧ Isotropic K ∧ moment p K ≠ ⊤ ∧
    IsLocallyFiniteMeasure (visits K) ∧ visits K = visits P + Q := by
  obtain ⟨prob,le,_,eq,h1,h2,h3,h4,h5⟩ := construct_law sm
  have shift := exact_shift eq h1 h2 h3 h4 h5
  refine ⟨prob,?_,iso_change a b sm,?_,?_,shift⟩
  · exact (Measure.absolutelyContinuous_of_le le).trans (fun s h => by simp [ac h])
  · have z : moment p (P+P) = moment p P + moment p P := by
      unfold moment
      rw [lintegral_add_measure]
    exact (lt_of_le_of_lt (lintegral_mono' le (le_refl (radiusPower p)))
      (show moment p (P+P) < ⊤ by rw [z]; exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr fin,lt_top_iff_ne_top.mpr fin⟩)).ne
  · rw [shift]
    constructor
    intro x
    obtain ⟨U,hU,hf⟩ := IsLocallyFiniteMeasure.finiteAtNhds (μ := visits P) x
    exact ⟨U,hU,by rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨hf,measure_lt_top _ _⟩⟩
end
end

/-! ## Fourier probes -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {J K h : Measure E}

def probe (J : Measure E) (w : E) := ∫ x, Real.cos ⟪w,x⟫ ∂J
def deficit (J : Measure E) (w : E) := 1 - probe J w

theorem cos_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) : Integrable (fun x => Real.cos (f x)) μ :=
  (integrable_const (1:ℝ)).mono' hf.cos.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

omit [FiniteDimensional ℝ E] in
theorem probe_add [IsFiniteMeasure J] [IsFiniteMeasure K] (w : E) :
    probe (J+K) w = probe J w + probe K w :=
  integral_add_measure (cos_int J (by fun_prop)) (cos_int K (by fun_prop))

omit [FiniteDimensional ℝ E] in
theorem probe_ct (J : Measure E) [IsFiniteMeasure J] : Continuous (probe J) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  refine continuousAt_of_dominated (F := fun u x => Real.cos ⟪u,x⟫)
    ?_ ?_ (integrable_const (1:ℝ)) ?_
  · exact Eventually.of_forall fun u => (cos_int J (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · exact Eventually.of_forall fun x => by fun_prop

omit [FiniteDimensional ℝ E] in
theorem probe_bound (J : Measure E) [IsProbabilityMeasure J] (w : E) :
    |probe J w| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (cos_int J (f := fun x => ⟪w,x⟫) (by fun_prop)).norm (integrable_const (1:ℝ))
    (fun x => by simp [Real.norm_eq_abs,Real.abs_cos_le_one])).trans (by simp))

omit [FiniteDimensional ℝ E] in
theorem probe_radial (ij : Isotropic J) {x y : E} (h : ‖x‖ = ‖y‖) :
    probe J y = probe J x := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  have hp : MeasurePreserving e J J := ⟨e.continuous.measurable,ij e⟩
  unfold probe
  rw [← hp.integral_comp e.toHomeomorph.measurableEmbedding (fun v => Real.cos ⟪y,v⟫)]
  simp [← he]

omit [FiniteDimensional ℝ E] in
theorem probe_sin (ij : Isotropic J) (w : E) : (∫ x, Real.sin ⟪w,x⟫ ∂J) = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  have hp : MeasurePreserving e J J := ⟨e.continuous.measurable,ij e⟩
  have h := hp.integral_comp e.toHomeomorph.measurableEmbedding (fun v => Real.sin ⟪w,v⟫)
  change (∫ x, Real.sin ⟪w,-x⟫ ∂J) = _ at h
  simp only [inner_neg_right,Real.sin_neg,integral_neg] at h
  linarith

theorem probe_conv [IsFiniteMeasure J] [IsFiniteMeasure K] (ik : Isotropic K) (w : E) :
    probe (J ∗ K) w = probe J w * probe K w := by
  have s : Integrable (fun x => Real.sin ⟪w,x⟫) K :=
    (integrable_const (1:ℝ)).mono' ((show Measurable (fun x : E => ⟪w,x⟫) by fun_prop).sin.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have m : Measurable (fun x : E => ⟪w,x⟫) := by fun_prop
  rw [probe,Measure.conv,integral_map_of_stronglyMeasurable measurable_add m.cos.stronglyMeasurable,
      integral_prod _ (cos_int _ (by fun_prop)),probe,← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [inner_add_right,Real.cos_add]
  rw [integral_sub ((cos_int K m).const_mul _) (s.const_mul _),
    integral_const_mul,integral_const_mul,probe_sin ik,mul_zero,sub_zero]
  rfl

theorem deficit_shift [IsProbabilityMeasure J] [IsProbabilityMeasure K] [IsFiniteMeasure h]
    (ij : Isotropic J) (ih : Isotropic h) (eq : Perturb J K h) (w : E)
    (den : 0 < 1 + deficit J w * probe h w) :
    deficit K w = deficit J w / (1 + deficit J w * probe h w) := by
  have t := congrArg (fun A => probe A w) eq
  dsimp only at t
  simp only [probe_add,probe_conv ih,probe_conv ij] at t
  rw [eq_div_iff den.ne']
  unfold deficit
  linarith
end

/-! ## Fractional moments -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {d p : ℝ} {e : E}

def W (d p : ℝ) (x z : E) := (1-Real.cos ⟪x,z⟫) * ‖z‖^(-d-p)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Wnn (d p : ℝ) (x z : E) : 0 ≤ W d p x z :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg (norm_nonneg _) _)

theorem Wint (dim : (Module.finrank ℝ E : ℝ) = d) (hp : 0 < p) (h2 : p < 2)
    (he : ‖e‖ = 1) : Integrable (W d p e) := by
  have hd : 1 ≤ d := by rw [← dim]; exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have g := twoPower_integrable (a := 2+(-d-p)) (b := -d-p) dim hd (by linarith) (by linarith)
  apply (g.const_mul (2:ℝ)).mono' (Measurable.aestronglyMeasurable (by unfold W; fun_prop))
  filter_upwards [show ∀ᵐ z : E, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Wnn _ _ _ _)]
  simp only [W,twoPower]
  split
  · rw [Real.rpow_add (norm_pos_iff.mpr hz),Real.rpow_two,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have le := abs_real_inner_le_norm e z
    rw [he,one_mul] at le
    have sq := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs] at sq
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := ⟪e,z⟫)]
  · exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos ⟪e,z⟫])
      (Real.rpow_nonneg (norm_nonneg _) _)

theorem Wpos (dim : (Module.finrank ℝ E : ℝ) = d) (hp : 0 < p) (h2 : p < 2)
    (he : ‖e‖ = 1) : 0 < ∫ z, W d p e z := by
  rw [integral_pos_iff_support_of_nonneg (Wnn d p e) (Wint dim hp h2 he)]
  let S := {z : E | Real.cos ⟪e,z⟫ < 1}
  have op : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have mem : Real.pi • e ∈ S := by
    simp [S,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  apply (op.measure_pos volume ⟨_,mem⟩).trans_le
  apply measure_mono
  intro z hz
  have nz : z ≠ 0 := by intro eq; simp [S,eq] at hz
  exact (mul_pos (sub_pos.mpr (show Real.cos ⟪e,z⟫ < 1 from hz))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) (-d-p))).ne'

omit [Nontrivial E] in
theorem Wrotate {x y : E} (eq : ‖x‖ = ‖y‖) (d p : ℝ) :
    (∫ z, W d p y z) = ∫ z, W d p x z := by
  let e := (Submodule.span ℝ {x-y})ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub eq
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (W d p y)]
  simp [W,← he]

omit [Nontrivial E] in
theorem Wscale (dim : (Module.finrank ℝ E : ℝ) = d) {r : ℝ} (hr : 0 < r) (p : ℝ) (e : E) :
    (∫ z, W d p (r • e) z) = r^p * ∫ z, W d p e z := by
  have t := volume.integral_comp_inv_smul_of_nonneg (W d p (r • e)) hr.le
  have aux (z : E) : W d p (r • e) (r⁻¹ • z) = r^(d+p) * W d p e z := by
    unfold W
    rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hr.ne',
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      Real.mul_rpow (inv_pos.mpr hr).le (norm_nonneg _),Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le,show -(-d-p)=d+p by ring]
    ring
  simp_rw [aux] at t
  rw [integral_const_mul,smul_eq_mul,← Real.rpow_natCast,dim,Real.rpow_add hr,mul_assoc] at t
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr d).ne' t.symm

theorem Wformula (dim : (Module.finrank ℝ E : ℝ) = d) (hp : 0 < p) (h2 : p < 2)
    (he : ‖e‖ = 1) (x : E) :
    (∫⁻ z, ENNReal.ofReal (W d p x z)) = radiusPower p x * ENNReal.ofReal (∫ z, W d p e z) := by
  by_cases hz : x = 0
  · simp [hz,W,radiusPower,Real.zero_rpow hp.ne']
  have xp := norm_pos_iff.mpr hz
  have eq : (∫ z, W d p x z) = ‖x‖^p * ∫ z, W d p e z :=
    (Wrotate (x := ‖x‖ • e) (y := x) (by simp [norm_smul,he]) d p).trans
      (Wscale dim xp p e)
  have pos := mul_pos (Real.rpow_pos_of_pos xp p) (Wpos dim hp h2 he)
  have hi : Integrable (W d p x) := by
    by_contra hn
    exact pos.ne' (eq.symm.trans (integral_undef hn))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (Wnn _ _ _)),eq,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  rfl

variable {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem deficit_nn (J : Measure E) [IsProbabilityMeasure J] (w : E) : 0 ≤ deficit J w :=
  sub_nonneg.mpr ((le_abs_self _).trans (probe_bound J w))

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem deficit_integral (J : Measure E) [IsProbabilityMeasure J] (w : E) :
    deficit J w = ∫ x, (1 - Real.cos ⟪w,x⟫) ∂J := by
  rw [integral_sub (integrable_const _) (cos_int J (by fun_prop))]
  simp [deficit,probe]

def transform (J : Measure E) (d p : ℝ) (w : E) := deficit J w * ‖w‖^(-d-p)

theorem moment_transform (dim : (Module.finrank ℝ E : ℝ) = d) (hp : 0 < p) (h2 : p < 2)
    (he : ‖e‖ = 1) (fin : moment p J ≠ ⊤) :
    Integrable (transform J d p) ∧
      (∫ w, transform J d p w) = (moment p J).toReal * ∫ z, W d p e z := by
  have eq : (∫⁻ w, ENNReal.ofReal (transform J d p w)) =
      moment p J * ENNReal.ofReal (∫ z, W d p e z) := by
    unfold moment
    rw [← lintegral_mul_const _ (by unfold radiusPower; fun_prop)]
    simp_rw [← Wformula dim hp h2 he]
    rw [lintegral_lintegral_swap (by unfold W; fun_prop)]
    apply lintegral_congr
    intro z
    have hi : Integrable (W d p · z) J := by
      simp only [W,real_inner_comm _ z]
      exact ((integrable_const _).sub (cos_int J (by fun_prop))).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => Wnn _ _ x z))]
    simp only [transform,deficit_integral,W,real_inner_comm _ z,integral_mul_const]
  have nn : 0 ≤ᵐ[volume] transform J d p :=
    Eventually.of_forall fun w => mul_nonneg (deficit_nn J w) (Real.rpow_nonneg (norm_nonneg _) _)
  have hi : Integrable (transform J d p) := by
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal nn).mpr ?_⟩
    · have := (probe_ct J).measurable
      exact Measurable.aestronglyMeasurable (by unfold transform deficit; fun_prop)
    · rw [eq]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr fin) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at eq
  have z := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae nn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Wpos dim hp h2 he).le] at z
  exact ⟨hi,z⟩

/-- Polar form of the moment variation for two laws. -/
theorem moment_difference (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (hp : 0 < p) (h2 : p < 2) (he : ‖e‖ = 1) (ij : Isotropic J) (ik : Isotropic K)
    (fj : moment p J ≠ ⊤) (fk : moment p K ≠ ⊤) :
    ((moment p K).toReal - (moment p J).toReal) * (∫ z, W d p e z) =
      area (volume : Measure E) * ∫ k in Ioi (0:ℝ),
        (deficit K (k • e) - deficit J (k • e)) * k^(-1-p) := by
  obtain ⟨u,h⟩ := moment_transform dim hp h2 he fj
  obtain ⟨v,g⟩ := moment_transform dim hp h2 he fk
  rw [sub_mul,← h,← g,← integral_sub v u]
  let F := fun k : ℝ => (deficit K (k • e) - deficit J (k • e)) * k^(-d-p)
  have eq (w : E) : transform K d p w - transform J d p w = F ‖w‖ := by
    have s : ‖‖w‖ • e‖ = ‖w‖ := by simp [norm_smul,he]
    unfold F transform deficit
    rw [probe_radial ij s,probe_radial ik s]; ring
  simp_rw [eq]
  rw [integral_fun_norm_addHaar]
  simp only [smul_eq_mul,nsmul_eq_mul,area,mul_assoc]
  congr 1
  congr 1
  have h1 : 1 ≤ Module.finrank ℝ E := by exact_mod_cast (show (1:ℝ) ≤ Module.finrank ℝ E by linarith)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  dsimp only [F]
  rw [← Real.rpow_natCast,Nat.cast_sub h1,Nat.cast_one,dim,mul_left_comm,← Real.rpow_add hk,
    show d-1+(-d-p) = -1-p by ring]
end

/-! ## Gaussian calculations -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {b d : ℝ}

def heat (b : ℝ) (x : E) := Real.exp (-b*‖x‖^2)
def mass (d b : ℝ) := (Real.pi/b)^(d/2)
def heatF (b u : ℝ) := Real.exp (-(u^2)/(4*b))

theorem heat_int (hb : 0 < b) : Integrable (heat b : E → ℝ) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b:ℂ)) (by simpa) 0 (0:E)).norm
  unfold heat
  simpa [Complex.norm_exp,heat,← Complex.ofReal_pow] using h

theorem heat_formula (hb : 0 < b) (w : E) (dim : (Module.finrank ℝ E : ℝ) = d) :
    (∫ x, heat b x * Real.cos ⟪w,x⟫) = mass d b * heatF b ‖w‖ := by
  have hc : 0 < (b:ℂ).re := by simpa
  have hh := integral_re (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc Complex.I w)
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hc] at hh
  have m : (↑(mass d b):ℂ) = (↑Real.pi/(b:ℂ))^((Module.finrank ℝ E:ℂ)/2) := by
    rw [mass,Complex.ofReal_cpow (by positivity),← dim]
    push_cast
    rfl
  have f : (↑(heatF b ‖w‖):ℂ) = Complex.exp (Complex.I^2 * (‖w‖:ℂ)^2 / (4*b)) := by
    rw [heatF,Complex.ofReal_exp,Complex.I_sq]
    push_cast
    ring_nf
  rw [← m,← f,← Complex.ofReal_mul] at hh
  simpa [Complex.exp_re,← Complex.ofReal_pow,heat] using hh

theorem heat_second_int (hb : 0 < b) :
    Integrable (fun x : E => ‖x‖^2 * heat b x) := by
  have h := (heat_int (E := E) (half_pos hb)).const_mul (2/b)
  apply h.mono' (Measurable.aestronglyMeasurable (by unfold heat; fun_prop))
  apply Eventually.of_forall
  intro x
  simp only [heat,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ‖x‖^2 * Real.exp (-b * ‖x‖^2) by positivity)]
  rw [show -(b/2)*‖x‖^2 = b/2*‖x‖^2 + -b*‖x‖^2 by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith [Real.add_one_le_exp (b/2*‖x‖^2)]

theorem heat_cos_int (hb : 0 < b) (w : E) :
    Integrable (fun x => heat b x * Real.cos ⟪w,x⟫) := by
  apply (heat_int hb).mono' (Measurable.aestronglyMeasurable (by unfold heat; fun_prop))
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < heat b x from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem heat_deriv_int (hb : 0 < b) (w : E) :
    HasDerivAt (fun a : ℝ => ∫ x, heat a x * Real.cos ⟪w,x⟫)
      (∫ x, -(‖x‖^2) * (heat b x * Real.cos ⟪w,x⟫)) b := by
  let F := fun (a : ℝ) (x : E) => heat a x * Real.cos ⟪w,x⟫
  let D := fun (a : ℝ) (x : E) => -(‖x‖^2) * F a x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (half_pos hb) ?_ (heat_cos_int hb w) ?_ ?_ (heat_second_int (half_pos hb)) ?_).2
  · exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable
      (by unfold F heat; fun_prop)
  · exact Measurable.aestronglyMeasurable (by unfold D F heat; fun_prop)
  · apply Eventually.of_forall
    intro x a ha
    rw [mem_ball,Real.dist_eq,abs_lt] at ha
    simp only [D,F,heat,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖x‖)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · apply Eventually.of_forall
    intro x a _
    have t := (((hasDerivAt_id' a).neg.mul_const (‖x‖^2)).exp).mul_const (Real.cos ⟪w,x⟫)
    unfold D F heat
    convert t using 1
    ring

theorem heat_deriv_formula (hb : 0 < b) (d u : ℝ) :
    HasDerivAt (fun a => mass d a * heatF a u)
      ((-d/(2*b)+u^2/(4*b^2)) * (mass d b * heatF b u)) b := by
  have h := (((hasDerivAt_const b Real.pi).div (hasDerivAt_id' b) hb.ne').rpow_const
    (p := d/2) (Or.inl (by dsimp; positivity))).mul
    (((hasDerivAt_const b (-(u^2))).div ((hasDerivAt_id' b).const_mul 4)
      (show 4*b ≠ 0 by positivity)).exp)
  unfold mass heatF
  convert h using 1
  rw [Real.rpow_sub_one (by positivity : Real.pi/b ≠ 0)]
  have hpi := Real.pi_pos
  field_simp
  ring

theorem heat_second_cos (hb : 0 < b) (w : E) (dim : (Module.finrank ℝ E : ℝ) = d) :
    (∫ x, ‖x‖^2 * (heat b x * Real.cos ⟪w,x⟫)) =
    (d/(2*b)-‖w‖^2/(4*b^2)) * (mass d b * heatF b ‖w‖) := by
  have h := (heat_deriv_int hb w).unique ((heat_deriv_formula hb d ‖w‖).congr_of_eventuallyEq
    ((lt_mem_nhds hb : ∀ᶠ a in 𝓝 b, 0 < a).mono fun a ha => heat_formula ha w dim))
  simp only [neg_mul,integral_neg] at h
  rw [neg_div] at h
  linarith

def tilted (d b θ : ℝ) (x : E) :=
  ((1-θ) + (θ*2*b/d)*‖x‖^2) * heat b x / mass d b

theorem tilted_transform (hb : 0 < b) (hd : 0 < d) (dim : (Module.finrank ℝ E : ℝ) = d)
    (θ : ℝ) (w : E) : (∫ x, tilted d b θ x * Real.cos ⟪w,x⟫) =
      heatF b ‖w‖ * (1-θ*‖w‖^2/(2*b*d)) := by
  have hm : 0 < mass d b := by unfold mass; positivity
  have sec : Integrable (fun x => ‖x‖^2 * (heat b x * Real.cos ⟪w,x⟫)) := by
    apply (heat_second_int hb).mono' (Measurable.aestronglyMeasurable (by unfold heat; fun_prop))
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖x‖),abs_mul,
      abs_of_pos (show 0 < heat b x from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) (sq_nonneg _)
  have eq (x : E) : tilted d b θ x * Real.cos ⟪w,x⟫ =
      ((1-θ)*(heat b x * Real.cos ⟪w,x⟫) +
      (θ*2*b/d)*(‖x‖^2*(heat b x * Real.cos ⟪w,x⟫)))/mass d b := by unfold tilted; ring
  simp_rw [eq]
  rw [integral_div, integral_add ((heat_cos_int hb w).const_mul _) (sec.const_mul _),
    integral_const_mul,integral_const_mul,heat_formula hb w dim,heat_second_cos hb w dim]
  field_simp
  ring
end

/-! ## Density estimates -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ} {d a p c : ℝ}

def law (f : E → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem law_integral (mf : Measurable f) (nf : ∀ x, 0 ≤ f x) (g : E → ℝ) :
    (∫ x, g x ∂law f) = ∫ x, f x * g x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (nf _)]

theorem law_prob (i : Integrable f) (nf : ∀ x, 0 ≤ f x) (h : ∫ z, f z = 1) :
    IsProbabilityMeasure (law f) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall nf),h,ENNReal.ofReal_one]

theorem law_iso (mf : Measurable f) (rad : ∀ x y : E, ‖x‖ = ‖y‖ → f x = f y) :
    Isotropic (law f) := by
  intro e
  ext S ms
  rw [Measure.map_apply e.continuous.measurable ms,law,
    withDensity_apply _ (e.continuous.measurable ms),withDensity_apply _ ms]
  have ev := e.measurePreserving.restrict_preimage ms
  rw [← ev.lintegral_comp mf.ennreal_ofReal]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal (rad z (e z) (e.norm_map z).symm)

theorem law_bound (mg : Measurable g) (hc : 0 ≤ c) (h : ∀ x, f x ≤ c*g x) :
    law f ≤ ENNReal.ofReal c • law g := by
  rw [law,law,← withDensity_smul _ mg.ennreal_ofReal]
  apply withDensity_mono
  refine Eventually.of_forall fun x => ?_
  simpa only [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hc] using ENNReal.ofReal_le_ofReal (h x)

theorem law_sqr [IsProbabilityMeasure (law f)] (mf : Measurable f)
    (hc : 0 < c) (b : ∀ x y, f x ≤ c * f (x+y) ∨ f y ≤ c * f (x+y)) :
    Controlled (law f ∗ law f) (law f) := by
  let C := ENNReal.ofReal c
  let F := fun z => ENNReal.ofReal (f z)
  have mF : Measurable F := mf.ennreal_ofReal
  refine ⟨c+c,by positivity,?_⟩
  rw [ENNReal.ofReal_add hc.le hc.le,add_smul]
  apply Measure.le_iff.mpr
  intro s ms
  let G := s.indicator (fun _ => (1:ℝ≥0∞))
  have mg : Measurable G := measurable_const.indicator ms
  have same (x : E) : (∫⁻ y, C * (F (x+y) * G (x+y))) = C * law f s := by
    rw [lintegral_add_left_eq_self (fun y => C*(F y*G y)) x,
      lintegral_const_mul _ (mF.mul mg)]
    have hl : (∫⁻ z, F z * G z) = law f s := by
      have h := lintegral_withDensity_eq_lintegral_mul volume mF mg
      rw [show (∫⁻ z, F z * G z) = _ from h.symm,lintegral_indicator_const ms]
      exact one_mul _
    rw [hl]
  have bound : (∫⁻ x, ∫⁻ y, F x * (C * (F (x+y) * G (x+y)))) = C * law f s := by
    have meas (x : E) : Measurable (fun y => C * (F (x+y) * G (x+y))) := by fun_prop
    simp_rw [lintegral_const_mul _ (meas _), same]
    rw [lintegral_mul_const _ mF]
    have z : (∫⁻ x, F x) = 1 := by
      have e := measure_univ (μ := law f)
      rwa [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
    rw [z,one_mul]
  have bound' : (∫⁻ x, ∫⁻ y, F y * (C * (F (x+y) * G (x+y)))) = C * law f s := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    simpa [add_comm] using bound
  have val : (law f ∗ law f) s = ∫⁻ x, ∫⁻ y, F x * (F y * G (x+y)) := by
    have eq : (law f ∗ law f) s = ∫⁻ z, G z ∂(law f ∗ law f) := by
      simp [G,lintegral_indicator_const ms]
    rw [eq,Measure.lintegral_conv mg,law,lintegral_withDensity_eq_lintegral_mul _ mF (by fun_prop)]
    apply lintegral_congr
    intro x
    rw [Pi.mul_apply,lintegral_withDensity_eq_lintegral_mul _ mF (by fun_prop),
      lintegral_const_mul _ (by fun_prop)]
    rfl
  rw [val,Measure.add_apply,Measure.smul_apply,smul_eq_mul,← bound]
  conv => rhs; rhs; rw [bound,← bound']
  rw [← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro y
  dsimp only
  rcases b x y with hx|hy
  · have le : F x ≤ C * F (x+y) := by unfold F C; rw [← ENNReal.ofReal_mul hc.le]; exact ENNReal.ofReal_le_ofReal hx
    apply le_add_left
    exact (mul_le_mul_of_nonneg_right le (zero_le _)).trans (le_of_eq (by ac_rfl))
  · have le : F y ≤ C * F (x+y) := by unfold F C; rw [← ENNReal.ofReal_mul hc.le]; exact ENNReal.ofReal_le_ofReal hy
    apply le_add_right
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right le (zero_le _)).trans (le_of_eq (by ac_rfl))) (zero_le _)
end

/-! ## Base step distribution -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d a p c : ℝ}

def student (d a c : ℝ) (x : E) := c * (1+‖x‖^2)^((-d-a)/2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
theorem st_pos (hc : 0 < c) (d a : ℝ) (x : E) : 0 < student d a c x := by
  unfold student; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
theorem st_ct (d a c : ℝ) : Continuous (student d a c : E → ℝ) :=
  continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun x => Or.inl (by positivity))

omit [Nontrivial E] in
theorem st_int (dim : (Module.finrank ℝ E : ℝ) = d) (ha : 0 < a) (c : ℝ) :
    Integrable (student d a c : E → ℝ) := by
  unfold student
  rw [show -d-a = -(d+a) by ring]
  exact (integrable_rpow_neg_one_add_norm_sq (r := d+a) (by linarith)).const_mul _

omit [Nontrivial E] in
theorem st_normal (dim : (Module.finrank ℝ E : ℝ) = d) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ IsProbabilityMeasure (law (student d a c : E → ℝ)) := by
  let M := ∫ x : E, student d a 1 x
  have pos : 0 < M := integral_pos_of_integrable_nonneg_nonzero (st_ct _ _ _)
    (st_int dim ha _) (fun x => (st_pos one_pos _ _ x).le) (st_pos one_pos _ _ (0:E)).ne'
  refine ⟨M⁻¹,inv_pos.mpr pos,law_prob (st_int dim ha _) (fun x => (st_pos (inv_pos.mpr pos) _ _ x).le) ?_⟩
  have eq (x : E) : student d a M⁻¹ x = M⁻¹ * student d a 1 x := by simp [student]
  simp_rw [eq,integral_const_mul]
  exact inv_mul_cancel₀ pos.ne'

omit [Nontrivial E] in
theorem st_iso (d a c : ℝ) : Isotropic (law (student d a c : E → ℝ)) :=
  law_iso (st_ct _ _ _).measurable (fun x y e => by simp [student,e])

omit [Nontrivial E] in
theorem st_square (hd : 0 < d) (ha : 0 < a) (hc : 0 < c)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    Controlled (law (student d a c : E → ℝ) ∗ law (student d a c)) (law (student d a c)) := by
  let q := (-d-a)/2
  apply law_sqr (st_ct _ _ _).measurable (show 0 < (1/4:ℝ)^q by positivity)
  have bound (x y : E) (h : ‖y‖ ≤ ‖x‖) :
      student d a c x ≤ (1/4:ℝ)^q * student d a c (x+y) := by
    have t : ‖x+y‖ ≤ 2*‖x‖ := by linarith [norm_add_le x y]
    have s : (1/4:ℝ)*(1+‖x+y‖^2) ≤ 1+‖x‖^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) t 2]
    unfold student
    rw [mul_left_comm _ c,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) s (by linarith)) hc.le
  intro x y
  rcases le_total ‖y‖ ‖x‖ with h|h
  · exact Or.inl (bound x y h)
  · exact Or.inr (by simpa [add_comm x y] using bound y x h)

theorem st_moment (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (hp : 0 < p) (ha : p < a) (hc : 0 < c) :
    moment p (law (student d a c : E → ℝ)) ≠ ⊤ := by
  have i := (twoPower_integrable (a := p) (b := -d-a+p) dim hd (by linarith) (by linarith)).const_mul c
  rw [moment,law,lintegral_withDensity_eq_lintegral_mul _ (st_ct _ _ _).measurable.ennreal_ofReal
    (by unfold radiusPower; fun_prop)]
  apply ne_top_of_le_ne_top i.lintegral_lt_top.ne
  apply lintegral_mono_ae
  filter_upwards [show ∀ᵐ x : E, x ≠ 0 from ae_iff.mpr (by simp)] with x hx
  rw [Pi.mul_apply,radiusPower,← ENNReal.ofReal_mul (st_pos hc _ _ x).le,student,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hc.le
  unfold twoPower
  split
  · apply mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by linarith)
  · have h := norm_pos_iff.mpr hx
    rw [Real.rpow_add h]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.le _)
    have le := Real.rpow_le_rpow_of_nonpos (pow_pos h 2) (show ‖x‖^2 ≤ 1+‖x‖^2 by linarith)
      (show (-d-a)/2 ≤ 0 by linarith)
    rwa [← Real.rpow_natCast_mul h.le,show (↑(2:ℕ):ℝ)*((-d-a)/2) = -d-a by push_cast; ring] at le
end

/-! ## Small frequency limit -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d a p c k : ℝ} {e : E}

def scaledW (d a : ℝ) (e : E) (k : ℝ) (z : E) :=
  (1-Real.cos ⟪e,z⟫) * (k^2+‖z‖^2)^((-d-a)/2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem scaled_bound (hd : 0 < d) (ha : 0 < a) (k : ℝ) (e : E) {z : E} (hz : z ≠ 0) :
    ‖scaledW d a e k z‖ ≤ W d a e z := by
  have zp := norm_pos_iff.mpr hz
  have nn := sub_nonneg.mpr (Real.cos_le_one ⟪e,z⟫)
  unfold scaledW W
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg nn (Real.rpow_nonneg (by positivity) _))]
  apply mul_le_mul_of_nonneg_left _ nn
  have le := Real.rpow_le_rpow_of_nonpos (pow_pos zp 2)
    (show ‖z‖^2 ≤ k^2+‖z‖^2 by nlinarith) (show (-d-a)/2 ≤ 0 by linarith)
  rwa [← Real.rpow_natCast_mul zp.le,show (↑(2:ℕ):ℝ)*((-d-a)/2) = -d-a by push_cast; ring] at le

omit [Nontrivial E] in
theorem st_rescale (dim : (Module.finrank ℝ E : ℝ) = d)
    (hc : 0 < c) [IsProbabilityMeasure (law (student d a c : E → ℝ))]
    (hk : 0 < k) (e : E) :
    deficit (law (student d a c)) (k • e) / k^a = c * ∫ z, scaledW d a e k z := by
  let F := fun x => student d a c x * (1 - Real.cos ⟪k • e,x⟫)
  have h := volume.integral_comp_inv_smul_of_nonneg F hk.le
  have aux (z : E) : F (k⁻¹ • z) = k^(d+a) * c * scaledW d a e k z := by
    unfold F student scaledW
    rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hk.ne',
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),
      show 1+(k⁻¹ * ‖z‖)^2 = k⁻¹^2 * (k^2+‖z‖^2) by field_simp,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (inv_pos.mpr hk).le,
      show (↑(2:ℕ):ℝ)*((-d-a)/2) = -(d+a) by push_cast; ring,
      Real.inv_rpow hk.le,Real.rpow_neg hk.le, inv_inv]
    ring
  simp_rw [aux] at h
  rw [integral_const_mul,smul_eq_mul,← Real.rpow_natCast,dim,Real.rpow_add hk] at h
  rw [deficit_integral,law_integral (st_ct _ _ _).measurable (fun x => (st_pos hc _ _ x).le),
    div_eq_iff (Real.rpow_pos_of_pos hk a).ne']
  change (∫ x, F x) = _
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hk d).ne'
  rw [← h]
  ring

theorem st_limit (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 0 < d)
    (ha : 0 < a) (ha2 : a < 2) (hc : 0 < c) (he : ‖e‖ = 1)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    let L := fun k : ℝ => deficit (law (student d a c)) (k • e) / k^a
    ∃ C : ℝ, 0 < C ∧ (∀ k > 0, |L k| ≤ C) ∧ Tendsto L (𝓝[>] 0) (𝓝 C) := by
  have wi := Wint dim ha ha2 he
  have bound (k : ℝ) : ∀ᵐ z, ‖scaledW d a e k z‖ ≤ W d a e z := by
    filter_upwards [show ∀ᵐ z : E, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
    exact scaled_bound hd ha k e hz
  have meas (k : ℝ) : AEStronglyMeasurable (scaledW d a e k) volume :=
    Measurable.aestronglyMeasurable (by unfold scaledW; fun_prop)
  refine ⟨c * ∫ z, W d a e z,mul_pos hc (Wpos dim ha ha2 he),?_,?_⟩
  · intro k hk
    dsimp only
    rw [st_rescale dim hc hk,abs_mul,abs_of_pos hc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (wi.mono' (meas k) (bound k)).norm wi (bound k))
  · have t : Tendsto (fun k : ℝ => ∫ z, scaledW d a e k z)
        (𝓝[>] 0) (𝓝 (∫ z, W d a e z)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall meas)
        (Eventually.of_forall bound) wi ?_
      filter_upwards [show ∀ᵐ z : E, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
      have zp := norm_pos_iff.mpr hz
      have ct : ContinuousAt (fun k : ℝ => scaledW d a e k z) 0 :=
        continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).rpow_const
          (Or.inl (by simp [hz])))
      have eq : scaledW d a e 0 z = W d a e z := by
        unfold scaledW W
        rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← Real.rpow_natCast_mul zp.le,
          show (↑(2:ℕ):ℝ)*((-d-a)/2) = -d-a by push_cast; ring]
      rw [← eq]
      exact ct.tendsto.mono_left nhdsWithin_le_nhds
    exact (t.const_mul c).congr' ((show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from self_mem_nhdsWithin).mono fun k hk => (st_rescale dim hc hk e).symm)
end

/-! ## Lower bounds -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d a p c k b : ℝ} {e : E}

theorem exp_poly (q : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → Real.exp (-b*u) ≤ C*(1+u)^(-q) := by
  let f := fun x : ℝ => x^q * Real.exp (-b*x)
  obtain ⟨R,ev⟩ := eventually_atTop.1
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q b hb).eventually
      (gt_mem_nhds one_pos)).and (eventually_ge_atTop (1:ℝ)))
  have h (x : ℝ) (hx : R ≤ x) : f x < 1 := (ev x hx).1
  have ct : ContinuousOn f (Icc 1 R) := by
    intro x hx
    have xp : 0 < x := zero_lt_one.trans_le hx.1
    exact ((continuousAt_id.rpow_const (Or.inl xp.ne')).mul
      (by fun_prop : ContinuousAt (fun x : ℝ => Real.exp (-b*x)) x)).continuousWithinAt
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn ct
  refine ⟨Real.exp b * max 1 M, by positivity,?_⟩
  intro u hu
  have up : 0 < 1+u := by linarith
  have le : f (1+u) ≤ max 1 M := by
    rcases le_total R (1+u) with l|l
    · exact (h _ l).le.trans (le_max_left _ _)
    · exact (le_abs_self _).trans ((hm _ ⟨by linarith,l⟩).trans (le_max_right _ _))
  rw [Real.rpow_neg up.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos up _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Real.exp_pos b).le)
  unfold f
  rw [mul_left_comm (Real.exp b), ← Real.exp_add,show b+-b*(1+u) = -b*u by ring,mul_comm]

theorem integrable_scaledW (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 0 < d)
    (ha : 0 < a) (ha2 : a < 2) (he : ‖e‖ = 1) (k : ℝ) :
    Integrable (scaledW d a e k) := by
  apply (Wint dim ha ha2 he).mono' (Measurable.aestronglyMeasurable (by unfold scaledW; fun_prop))
  filter_upwards [show ∀ᵐ z : E, z ≠ 0 from ae_iff.mpr (by simp)] with z hz
  exact scaled_bound hd ha _ _ hz

theorem st_lower (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 0 < d)
    (ha : 0 < a) (ha2 : a < 2) (hc : 0 < c) (he : ‖e‖ = 1)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    ∃ C : ℝ, 0 < C ∧ ∀ w : E, w ≠ 0 →
      C*‖w‖^a * (1+‖w‖^2)^((-d-a)/2) ≤ deficit (law (student d a c)) w := by
  have hi := integrable_scaledW dim hd ha ha2 he
  have pos : 0 < ∫ z, scaledW d a e 1 z := by
    have ct : Continuous (scaledW d a e 1) :=
      (continuous_const.sub (by fun_prop : Continuous (fun z => Real.cos ⟪e,z⟫))).mul
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun z => Or.inl (by positivity))
    apply integral_pos_of_integrable_nonneg_nonzero (x := Real.pi • e) ct (hi 1)
    · exact fun z => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
        (Real.rpow_nonneg (by positivity) _)
    · unfold scaledW
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,Real.cos_pi]
      positivity
  refine ⟨c * ∫ z, scaledW d a e 1 z,mul_pos hc pos,?_⟩
  intro w hw
  have wp := norm_pos_iff.mpr hw
  have eq := (div_eq_iff (Real.rpow_pos_of_pos wp a).ne').mp (st_rescale dim hc wp e)
  unfold deficit at *
  rw [probe_radial (st_iso d a c) (show ‖w‖ = ‖‖w‖ • e‖ by simp [norm_smul,he])] at eq
  rw [eq]
  let m := (1+‖w‖^2)^((-d-a)/2)
  have aux : m * (∫ z, scaledW d a e 1 z) ≤ ∫ z, scaledW d a e ‖w‖ z := by
    rw [← integral_const_mul]
    apply integral_mono ((hi 1).const_mul m) (hi _)
    intro z
    dsimp only [scaledW,m]
    rw [mul_left_comm,← Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.cos_le_one _))
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖z‖)]) (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux hc.le)
    (Real.rpow_nonneg wp.le a))
  exact le_of_eq (by unfold m; ring)
end

/-! ## Transience by Gaussian tests -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d a p c : ℝ} {e : E}
  {J : Measure E} [IsProbabilityMeasure J]

omit [Nontrivial E] in
theorem heat_pair (dim : (Module.finrank ℝ E : ℝ) = d) (J : Measure E) [IsProbabilityMeasure J] :
    (∫ w, heat 1 w * probe J w) = ∫ x, mass d 1 * heatF 1 ‖x‖ ∂J := by
  unfold probe
  simp_rw [← integral_const_mul]
  have hi : Integrable (Function.uncurry (fun w x : E => heat 1 w * Real.cos ⟪w,x⟫))
      (volume.prod J) := by
    apply ((heat_int one_pos).mul_prod (integrable_const (1:ℝ))).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry heat; fun_prop))
    apply Eventually.of_forall
    intro z
    simp only [Function.uncurry,mul_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (show 0 < heat 1 z.1 from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    simp_rw [real_inner_comm x _]
    exact heat_formula one_pos x dim

omit [Nontrivial E] in
theorem probe_steps (ij : Isotropic J) (w : E) (n : ℕ) :
    probe (steps J n) w = (probe J w)^n := by
  induction n with
  | zero => simp [steps,probe]
  | succ n ih => rw [steps,probe_conv (iso_steps ij n),ih,pow_succ']

theorem transient_of_bound (dim : (Module.finrank ℝ E : ℝ) = d) (ij : Isotropic J)
    {U : E → ℝ} (hu : Integrable U)
    (le : ∀ w : E, w ≠ 0 → 0 < deficit J w ∧ heat 1 w * 2 ≤ U w * deficit J w) :
    IsLocallyFiniteMeasure (visits J) := by
  let f := fun x : E => mass d 1 * heatF 1 ‖x‖
  have fp (x : E) : 0 < f x := by unfold f mass heatF; positivity
  have ct : Continuous f := by unfold f heatF; fun_prop
  have fi (n : ℕ) : Integrable f (steps J n) := by
    apply (integrable_const (mass d 1)).mono' ct.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (fp _)]
    exact mul_le_of_le_one_right (by unfold mass; positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
  have gi (n : ℕ) : Integrable (fun w => heat 1 w * probe (steps J n) w) := by
    apply (heat_int one_pos).mono' ((show Continuous (fun w : E => heat 1 w) by
      unfold heat; fun_prop).mul (probe_ct _)).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < heat 1 w from Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (probe_bound _ _)
  have bound (n : ℕ) : (∑ i ∈ Finset.range n, ∫ x, f x ∂steps J i) ≤ ∫ w, U w := by
    unfold f
    simp_rw [← heat_pair dim]
    rw [← integral_finset_sum _ (fun i _ => gi i)]
    apply integral_mono_ae (integrable_finset_sum _ (fun i _ => gi i)) hu
    filter_upwards [show ∀ᵐ w : E, w ≠ 0 from ae_iff.mpr (by simp)] with w hw
    simp only [probe_steps ij,← Finset.mul_sum]
    obtain ⟨pos,bnd⟩ := le w hw
    apply le_of_mul_le_mul_right _ pos
    apply le_trans _ bnd
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have absle := pow_le_one₀ (abs_nonneg _) (probe_bound J w) (n := n)
    rw [← abs_pow] at absle
    unfold deficit
    linarith [geom_sum_mul (probe J w) n,(abs_le.mp absle).1]
  have total : (∫⁻ x, ENNReal.ofReal (f x) ∂visits J) < ⊤ := by
    rw [visits,lintegral_sum_measure,ENNReal.tsum_eq_iSup_nat]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ w, U w)) (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
    have h := ENNReal.ofReal_le_ofReal (bound n)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun x => (fp x).le))] at h
    have eq (i : ℕ) := ofReal_integral_eq_lintegral_ofReal (fi i)
      (Eventually.of_forall (fun x => (fp x).le))
    simpa only [eq] using h
  constructor
  intro x
  let t := ENNReal.ofReal (f x/2)
  have ht : 0 < t := ENNReal.ofReal_pos.mpr (half_pos (fp x))
  have lt := (mul_meas_ge_le_lintegral (μ := visits J) ct.measurable.ennreal_ofReal t).trans_lt total
  refine ⟨{y | t ≤ ENNReal.ofReal (f y)},?_,lt_top_iff_ne_top.mpr (fun e => lt.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨ht.ne',e⟩)))⟩
  exact (ct.continuousAt.eventually (lt_mem_nhds (half_lt_self (fp x)))).mono
    fun y hy => ENNReal.ofReal_le_ofReal hy.le

theorem st_transient (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (ha : 0 < a) (ha2 : a < 2) (had : a < d) (hc : 0 < c)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    IsLocallyFiniteMeasure (visits (law (student d a c : E → ℝ))) := by
  obtain ⟨v,hv⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨C,cp,low⟩ := st_lower dim (zero_lt_one.trans_le hd) ha ha2 hc hv
  obtain ⟨M,mp,high⟩ := exp_poly ((d+a)/2 + (d+1)/2) (one_pos : (0:ℝ) < 1)
  have hi := (twoPower_integrable (a := -a) (b := -d-1) dim hd (by linarith)
    (by linarith)).const_mul (2*M/C)
  apply transient_of_bound dim (st_iso d a c) hi
  intro w hw
  have wp := norm_pos_iff.mpr hw
  have u : 0 < 1+‖w‖^2 := by positivity
  refine ⟨lt_of_lt_of_le (by positivity) (low w hw),?_⟩
  have factor : (1+‖w‖^2)^(-(d+1)/2) ≤ twoPower (-a) (-d-1) ‖w‖ * ‖w‖^a := by
    unfold twoPower
    split
    · rw [← Real.rpow_add wp,neg_add_cancel,Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖w‖]) (by linarith)
    · next h =>
      have t := Real.rpow_le_rpow_of_nonpos (pow_pos wp 2)
        (show ‖w‖^2 ≤ 1+‖w‖^2 by linarith) (show -(d+1)/2 ≤ 0 by linarith)
      rw [← Real.rpow_natCast_mul wp.le,show (↑(2:ℕ):ℝ)*(-(d+1)/2) = -d-1 by push_cast; ring] at t
      exact t.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (le_of_not_ge h) ha.le))
  have h := high (‖w‖^2) (sq_nonneg _)
  rw [show -((d+a)/2+(d+1)/2) = ((-d-a)/2) + (-(d+1)/2) by ring,
    Real.rpow_add u] at h
  have nn : 0 ≤ twoPower (-a) (-d-1) ‖w‖ := by unfold twoPower; split <;> positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (low w hw) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left factor (by positivity)) mp.le) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by field_simp; ring)
end

/-! ## Smooth positive increments -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}

def rate (R : ℝ) := 1/(2*R^2)
def bump (d R t θ : ℝ) (x : E) := t * tilted d (rate R) θ x

theorem rate_pos (hr : 0 < R) : 0 < rate R := by unfold rate; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem bump_smooth (d R t θ : ℝ) : ContDiff ℝ ∞ (bump d R t θ : E → ℝ) := by
  unfold bump tilted heat
  have h : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_norm_sq ℝ
  exact contDiff_const.mul (((contDiff_const.add (contDiff_const.mul h)).mul
    (contDiff_const.mul h).exp).div_const _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem bump_pos (hd : 0 < d) (hr : 0 < R) (ht : 0 < t) (hh : θ ∈ Ioo (0:ℝ) 1) (x : E) :
    0 < bump d R t θ x := by
  have hp := rate_pos hr
  have hθ := hh.1
  have h1 := sub_pos.mpr hh.2
  unfold bump tilted heat mass
  positivity

theorem bump_int (hr : 0 < R) (d t θ : ℝ) :
    Integrable (bump d R t θ : E → ℝ) := by
  have i := (((heat_int (E := E) (rate_pos hr)).const_mul (1-θ)).add
    ((heat_second_int (rate_pos hr)).const_mul (θ*2*rate R/d))).div_const (mass d (rate R))
  apply (i.const_mul t).congr
  exact Eventually.of_forall fun x => by simp [bump,tilted,add_mul,mul_assoc]

theorem bump_fin (hr : 0 < R) (d t θ : ℝ) :
    IsFiniteMeasure (law (bump d R t θ : E → ℝ)) :=
  isFiniteMeasure_withDensity (bump_int hr _ _ _).lintegral_lt_top.ne

theorem bump_iso (d R t θ : ℝ) : Isotropic (law (bump d R t θ : E → ℝ)) :=
  law_iso (bump_smooth _ _ _ _).continuous.measurable (fun x y h => by simp [bump,tilted,heat,h])

theorem bump_probe (dim : (Module.finrank ℝ E : ℝ) = d)
    (hd : 0 < d) (hr : 0 < R) (ht : 0 < t) (hh : θ ∈ Ioo (0:ℝ) 1) (w : E) :
    probe (law (bump d R t θ)) w = t * gaussianFactor d θ (R*‖w‖) := by
  rw [probe,law_integral (bump_smooth _ _ _ _).continuous.measurable
    (fun x => (bump_pos hd hr ht hh x).le)]
  simp only [bump,mul_assoc]
  rw [integral_const_mul,tilted_transform (rate_pos hr) hd dim]
  unfold gaussianFactor heatF rate
  rw [Real.rpow_two]
  congr 2
  · congr 1; field_simp; ring
  · congr 1; field_simp; ring

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem bump_control (hd : 0 < d) (hc : 0 < c) (hr : 0 < R) (a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ t θ : ℝ, 0 < t → θ ∈ Ioo (0:ℝ) 1 → ∀ x : E,
      bump d R t θ x ≤ t * (L * student d a c x) := by
  let b := rate R
  have hb : 0 < b := rate_pos hr
  obtain ⟨M,mp,le⟩ := exp_poly ((d+a)/2+1) hb
  have hm : 0 < mass d b := by unfold mass; positivity
  refine ⟨(1+2*b/d)*M/(mass d b*c),by positivity,?_⟩
  intro t θ ht hh x
  apply mul_le_mul_of_nonneg_left _ ht.le
  have coef : 1-θ+θ*2*b/d*‖x‖^2 ≤ (1+2*b/d)*(1+‖x‖^2) := by
    have h1 : θ*2*b/d ≤ 2*b/d := by
      apply div_le_div_of_nonneg_right _ hd.le
      nlinarith [hh.2]
    nlinarith [hh.1,mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖),sq_nonneg ‖x‖,
      show 0 < 2*b/d by positivity]
  have up : 0 < 1+‖x‖^2 := by positivity
  unfold tilted student
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul coef (le _ (sq_nonneg ‖x‖))
    (Real.exp_pos _).le (by positivity)) hm.le)
  rw [show -((d+a)/2+1) = (-d-a)/2-1 by ring,Real.rpow_sub_one up.ne']
  exact le_of_eq (by field_simp; ring)

theorem bump_small (hd : 0 < d) (ha : 0 < a) (hc : 0 < c) (hr : 0 < R)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ θ ∈ Ioo (0:ℝ) 1,
      SmallChange (law (student d a c : E → ℝ)) (law (bump d R t θ)) := by
  obtain ⟨L,hL,le⟩ := bump_control (E := E) hd hc hr a
  let J := law (student d a c : E → ℝ)
  haveI := scaled_fin (c := ENNReal.ofReal L) ENNReal.ofReal_ne_top J
  have a' : Controlled (ENNReal.ofReal L • J) J := ⟨L,hL,le_rfl⟩
  filter_upwards [small_uniform a' (st_square hd ha hc), self_mem_nhdsWithin] with t ok ht
  intro θ hh
  apply ok _ (bump_fin hr _ _ _)
  rw [← mul_smul,← ENNReal.ofReal_mul (show 0 ≤ t from le_of_lt ht)]
  apply law_bound (st_ct _ _ _).measurable (mul_nonneg (le_of_lt ht) hL.le)
  intro x
  rw [mul_assoc t L]
  exact le t θ ht hh x
end

/-! ## Sign of the moment change -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {e : E} {J K : Measure E} [IsProbabilityMeasure J] [IsProbabilityMeasure K]

def radialD (J : Measure E) (e : E) (k : ℝ) := deficit J (k • e)
def ratio (J : Measure E) (e : E) (a k : ℝ) := radialD J e k / k^a
def testI (J : Measure E) (e : E) (d p a R t θ : ℝ) :=
  variation d (2*a-p) (ratio J e a)
    (fun R θ u => radialD J e (u/R) * gaussianFactor d θ u) R t θ

omit [FiniteDimensional ℝ E] in
theorem radial_bound (J : Measure E) [IsProbabilityMeasure J] (e : E) (k : ℝ) :
    |radialD J e k| ≤ 2 := by
  unfold radialD deficit
  obtain ⟨l,h⟩ := abs_le.mp (probe_bound J (k • e))
  rw [abs_le]
  constructor <;> linarith

theorem scaling_algebra (D G t U X Y Z : ℝ) (pos : 0<X) (den : 0<1+D*(t*G))
    (eq : Y*X^2=Z*U) :
    (D/(1+D*(t*G))-D)*Y = (-t*Z) * ((D/X)^2*(U*G)/(1+t*(D*G))) := by
  rw [mul_left_comm D t G] at den ⊢
  rw [(eq_div_iff (by positivity : X^2 ≠ 0)).mpr eq]
  field_simp
  ring

theorem scaled_difference (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (he : ‖e‖ = 1) (ij : Isotropic J) (hr : 0 < R) (ht : 0 < t) (st : t < 1/4)
    (hh : θ ∈ Ioo (0:ℝ) 1) (eq : Perturb J K (law (bump d R t θ))) (a p : ℝ) :
    R * (∫ k in Ioi (0:ℝ), (deficit K (k • e) - deficit J (k • e)) * k^(-1-p)) =
    (-t * R^(1-(2*a-p))) * testI J e d p a R t θ := by
  haveI := bump_fin (E := E) hr d t θ
  let F := fun k : ℝ => (deficit K (k • e) - deficit J (k • e)) * k^(-1-p)
  have sc := integral_comp_mul_right_Ioi F 0 (inv_pos.mpr hr)
  simp only [← div_eq_mul_inv, inv_inv, smul_eq_mul, zero_div] at sc
  change R * (∫ k in Ioi (0:ℝ), F k) = _
  rw [← sc,testI,variation,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  have hk := div_pos hu hr
  have pr := bump_probe dim (zero_lt_one.trans_le hd) hr ht hh ((u/R) • e)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk,he,mul_one,mul_div_cancel₀ _ hr.ne'] at pr
  have den : 0 < 1 + deficit J ((u/R) • e) * probe (law (bump d R t θ)) ((u/R) • e) := by
    rw [pr,mul_left_comm _ t]
    apply lt_trans (by norm_num : (0:ℝ)<1/2)
    apply denom_lower (by rwa [abs_of_pos ht])
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (gaussianFactor_bound hd
      ⟨hh.1.le,hh.2.le⟩ u)).trans (radial_bound J e _)
  dsimp only [F,ratio,radialD]
  rw [deficit_shift ij (bump_iso _ _ _ _) eq _ den,pr]
  rw [pr] at den
  rw [show tiltFn d (2*a-p) θ u = u^(2*a-p-1) * gaussianFactor d θ u by
    unfold tiltFn gaussFn gaussianFactor; ring]
  apply scaling_algebra _ _ _ _ _ _ _ (Real.rpow_pos_of_pos hk _) den
  rw [← Real.rpow_mul_natCast hk.le, ← Real.rpow_add hk,
    show -1-p+a*↑(2:ℕ)=2*a-p-1 by push_cast; ring,Real.div_rpow hu.le hr.le,
    show 1-(2*a-p)=-(2*a-p-1) by ring,Real.rpow_neg hr.le,div_eq_mul_inv,mul_comm]

variable [Nontrivial E]
theorem moment_signs (dim : (Module.finrank ℝ E : ℝ) = d) (hd : 1 ≤ d)
    (hp : 0 < p) (h2 : p < 2) (he : ‖e‖ = 1) (ij : Isotropic J) (ik : Isotropic K)
    (fj : moment p J ≠ ⊤) (fk : moment p K ≠ ⊤)
    (hr : 0 < R) (ht : 0 < t) (st : t < 1/4)
    (hh : θ ∈ Ioo (0:ℝ) 1) (eq : Perturb J K (law (bump d R t θ))) (a : ℝ) :
    (testI J e d p a R t θ = 0 → moment p K = moment p J) ∧
    (testI J e d p a R t θ < 0 → moment p J < moment p K) := by
  have h := moment_difference dim hd hp h2 he ij ik fj fk
  have sc := scaled_difference dim hd he ij hr ht st hh eq a p
  have wp := Wpos dim hp h2 he
  have ap := area_pos (volume : Measure E)
  constructor
  · intro z
    rw [z,mul_zero] at sc
    rw [(mul_eq_zero.mp sc).resolve_left hr.ne',mul_zero] at h
    exact (ENNReal.toReal_eq_toReal_iff' fk fj).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right wp.ne'))
  · intro s
    have u := mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (Real.rpow_pos_of_pos hr (1-(2*a-p)))) s
    rw [← sc] at u
    have v := mul_pos ap (pos_of_mul_pos_right u hr.le)
    rw [← h] at v
    exact (ENNReal.toReal_lt_toReal fj fk).mp (sub_pos.mp (pos_of_mul_pos_left v wp.le))
end

/-! ## The subcritical examples -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {J : Measure E} [IsProbabilityMeasure J]

/-- A transient isotropic probability law with a density and finite moment. -/
def Admissible (p : ℝ) (J : Measure E) : Prop :=
  IsProbabilityMeasure J ∧ J ≪ volume ∧ Isotropic J ∧ moment p J ≠ ⊤ ∧
    IsLocallyFiniteMeasure (visits J)

/-- The dominating law K and its exact, strictly positive smooth Green increment. -/
def Increased (p : ℝ) (J K : Measure E) : Prop :=
  Admissible p K ∧ K ≠ J ∧ ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ Integrable f ∧
    (∀ x, 0 < f x) ∧ visits K = visits J + law f

theorem increased_bump [IsLocallyFiniteMeasure (visits J)]
    (hd : 0 < d) (hr : 0 < R) (ht : 0 < t) (hh : θ ∈ Ioo (0:ℝ) 1)
    (ac : J ≪ volume) (ij : Isotropic J) (fj : moment p J ≠ ⊤)
    (sm : SmallChange J (law (bump d R t θ))) :
    Increased p J (newLaw J (law (bump d R t θ))) := by
  haveI := bump_fin (E := E) hr d t θ
  obtain ⟨prob,ak,ik,fk,lk,sh⟩ := shift_law ac ij (bump_iso _ _ _ _) fj sm
  have hi := bump_int (E := E) hr d t θ
  have hp := bump_pos (E := E) hd hr ht hh
  refine ⟨⟨prob,ak,ik,fk,lk⟩,?_,_,bump_smooth _ _ _ _,hi,hp,sh⟩
  intro e
  rw [e] at sh
  have z := (Measure.add_right_inj (visits J) 0 _).mp ((add_zero _).trans sh)
  have pos := integral_pos_of_integrable_nonneg_nonzero
    (bump_smooth _ _ _ _).continuous hi (fun x => (hp x).le) (hp 0).ne'
  have nz := congrArg (fun A : Measure E => A univ) z
  dsimp only [law] at nz
  rw [Measure.coe_zero,Pi.zero_apply,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => (hp x).le)] at nz
  exact (ENNReal.ofReal_pos.mpr pos).ne nz

variable [Nontrivial E]

/-- Theorem 1(ii). The two witnesses can share the same base law. -/
theorem subcritical_tilts (hp : 0 < p) (hpd : p < (Module.finrank ℝ E : ℝ))
    (hs : (Module.finrank ℝ E : ℝ) + p < 4) :
    ∃ J K L : Measure E, Admissible p J ∧ Increased p J K ∧ Increased p J L ∧
      moment p K = moment p J ∧ moment p J < moment p L ∧
      ∃ R t θ ψ : ℝ, 0 < R ∧ 0 < t ∧ θ ∈ Ioo (0:ℝ) 1 ∧ ψ ∈ Ioo (0:ℝ) 1 ∧
        visits K = visits J + law (bump (Module.finrank ℝ E) R t θ) ∧
        visits L = visits J + law (bump (Module.finrank ℝ E) R t ψ) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have dp := zero_lt_one.trans_le hd
  obtain ⟨a,pa,am,ht⟩ := choose_tail hpd hs
  obtain ⟨ad,a2⟩ := lt_min_iff.mp am
  have ha := hp.trans pa
  obtain ⟨c,hc,prob⟩ := st_normal (E := E) rfl ha
  let J := law (student d a c : E → ℝ)
  haveI : IsProbabilityMeasure J := prob
  have ac : J ≪ volume := withDensity_absolutelyContinuous _ _
  have ij : Isotropic J := st_iso _ _ _
  have fj : moment p J ≠ ⊤ := st_moment rfl hd hp pa hc
  haveI tr : IsLocallyFiniteMeasure (visits J) := st_transient rfl hd ha a2 ad hc
  obtain ⟨e,he⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨C,hC,b,l⟩ := st_limit rfl dp ha a2 hc he
  have md : Measurable (radialD J e) := by
    have := (probe_ct J).measurable
    unfold radialD deficit
    fun_prop
  have ml : Measurable (ratio J e a) := by unfold ratio; fun_prop
  let P := fun R t : ℝ => t < 1/4 ∧ ∀ θ ∈ Ioo (0:ℝ) 1, SmallChange J (law (bump d R t θ))
  have valid (R : ℝ) (hr : 0 < R) : ∀ᶠ t in 𝓝[>] (0:ℝ), P R t := by
    filter_upwards [bump_small (E := E) dp ha hc hr,
      Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with t ok st
    exact ⟨st.2,ok⟩
  obtain ⟨R,t,θ,ψ,hr,pt,⟨st,sm⟩,hθ,hψ,hz,hn⟩ :=
    gaussian_signs hd ht hC ml b l md (fun k _ => radial_bound J e k) P valid
  let K := fun v => newLaw J (law (bump d R t v))
  have inc (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : Increased p J (K v) :=
    increased_bump dp hr pt hv ac ij fj (sm v hv)
  have signs (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
      (testI J e d p a R t v = 0 → moment p (K v) = moment p J) ∧
      (testI J e d p a R t v < 0 → moment p J < moment p (K v)) := by
    obtain ⟨pk,_,ik,fk,_⟩ := (inc v hv).1
    haveI := bump_fin (E := E) hr d t v
    exact moment_signs rfl hd hp (pa.trans a2) he ij ik fj fk hr pt st hv
      (construct_law (sm v hv)).2.2.2.1 a
  refine ⟨J,K θ,K ψ,⟨prob,ac,ij,fj,tr⟩,inc θ hθ,inc ψ hψ,(signs θ hθ).1 hz,(signs ψ hψ).2 hn,
    R,t,θ,ψ,hr,pt,hθ,hψ,?_,?_⟩
  · haveI := bump_fin (E := E) hr d t θ
    exact (shift_law ac ij (bump_iso _ _ _ _) fj (sm θ hθ)).2.2.2.2.2
  · haveI := bump_fin (E := E) hr d t ψ
    exact (shift_law ac ij (bump_iso _ _ _ _) fj (sm ψ hψ)).2.2.2.2.2

theorem subcritical (hp : 0 < p) (hpd : p < (Module.finrank ℝ E : ℝ))
    (hs : (Module.finrank ℝ E : ℝ) + p < 4) :
    ∃ J K L : Measure E, Admissible p J ∧ Increased p J K ∧ Increased p J L ∧
      moment p K = moment p J ∧ moment p J < moment p L := by
  obtain ⟨J,K,L,hj,hk,hl,eq,lt,_⟩ := subcritical_tilts hp hpd hs
  exact ⟨J,K,L,hj,hk,hl,eq,lt⟩
end

/-! ## The endpoint example -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {J K h : Measure E}

/-- Integrating the parallelogram identity against a symmetric second factor. -/
theorem moment_two_conv (J : Measure E) [IsFiniteMeasure K] (ik : Isotropic K) :
    moment 2 (J ∗ K) = moment 2 J * K univ + moment 2 K * J univ := by
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  have mp : MeasurePreserving e K K := ⟨e.continuous.measurable,ik e⟩
  have m : Measurable (radiusPower 2 : E → ℝ≥0∞) := by unfold radiusPower; fun_prop
  have eq (x : E) :
      (∫⁻ y, radiusPower 2 (x+y) ∂K) = radiusPower 2 x * K univ + moment 2 K := by
    have tr := mp.lintegral_comp (f := fun y => radiusPower 2 (x+y)) (by fun_prop)
    change (∫⁻ y, radiusPower 2 (x + -y) ∂K) = _ at tr
    apply (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)).mp
    rw [two_mul,two_mul]
    calc
      _ = (∫⁻ y, radiusPower 2 (x+y) ∂K) + (∫⁻ y, radiusPower 2 (x + -y) ∂K) := by rw [tr]
      _ = ∫⁻ y, (radiusPower 2 x + radiusPower 2 y) + (radiusPower 2 x + radiusPower 2 y) ∂K := by
        rw [← lintegral_add_left (by fun_prop)]
        apply lintegral_congr
        intro y
        simp only [radiusPower,Real.rpow_two,← sub_eq_add_neg]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity),norm_add_sq_real,norm_sub_sq_real]
        congr 1
        ring
      _ = _ := by
        rw [lintegral_add_left (by fun_prop),lintegral_add_left measurable_const,lintegral_const]
        rfl
  rw [moment,Measure.lintegral_conv m]
  simp_rw [eq]
  rw [lintegral_add_left (by fun_prop),lintegral_mul_const _ m,lintegral_const]
  rfl

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem moment_add (J K : Measure E) (p : ℝ) :
    moment p (J+K) = moment p J + moment p K := by unfold moment; rw [lintegral_add_measure]

theorem preserve_two [IsProbabilityMeasure J] [IsProbabilityMeasure K] [IsFiniteMeasure h]
    (ij : Isotropic J) (ih : Isotropic h) (eq : Perturb J K h)
    (fj : moment 2 J ≠ ⊤) (fk : moment 2 K ≠ ⊤) (le : h ≤ K) :
    moment 2 K = moment 2 J := by
  have fh : moment 2 h ≠ ⊤ := (lt_of_le_of_lt (lintegral_mono' le
    (le_refl (radiusPower (E := E) 2))) (lt_top_iff_ne_top.mpr fk)).ne
  have s := congrArg (moment 2) eq
  simp only [moment_add,moment_two_conv _ ih,moment_two_conv _ ij,conv_mass,
    measure_univ,one_mul,mul_one,add_mul] at s
  have fin : moment 2 J * h univ + moment 2 h + (moment 2 K * h univ + moment 2 h) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top fj (measure_ne_top _ _),fh⟩,ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top fk (measure_ne_top _ _),fh⟩⟩
  apply (ENNReal.add_left_inj fin).mp
  exact (add_assoc _ _ _).symm.trans (s.trans (by ac_rfl))

variable [Nontrivial E]
/-- Proposition 5, attainment of equality by distinct laws. -/
theorem endpoint_equality (hd : 3 ≤ (Module.finrank ℝ E : ℝ)) :
    ∃ J K : Measure E, Admissible 2 J ∧ Increased 2 J K ∧ moment 2 K = moment 2 J := by
  let d : ℝ := Module.finrank ℝ E
  have dp : 0 < d := by unfold d; linarith
  have h3 : 2 < d := by unfold d; linarith
  have ha : (0:ℝ) < 3 := by norm_num
  obtain ⟨c,hc,prob⟩ := st_normal (E := E) rfl ha
  let J := law (student d 3 c : E → ℝ)
  haveI : IsProbabilityMeasure J := prob
  have ac : J ≪ volume := withDensity_absolutelyContinuous _ _
  have ij : Isotropic J := st_iso _ _ _
  have fj : moment 2 J ≠ ⊤ := st_moment rfl (by linarith : 1 ≤ d) (by norm_num)
    (by norm_num : (2:ℝ) < 3) hc
  haveI tr := transient h3 ac (shell_from_geometry (newton_shell rfl h3) ac ij)
  obtain ⟨t,sm,pt⟩ := ((bump_small (E := E) dp ha hc one_pos).and self_mem_nhdsWithin).exists
  have hh : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have inc := increased_bump dp one_pos pt hh ac ij fj (sm _ hh)
  haveI := bump_fin (E := E) one_pos d t (1/2)
  obtain ⟨pk,_,_,eq,_,_,_,_,le⟩ := construct_law (sm _ hh)
  exact ⟨J,_,⟨prob,ac,ij,fj,tr⟩,inc,preserve_two ij (bump_iso _ _ _ _) eq fj inc.1.2.2.2.1 le⟩
end

/-! ## Uniform ball bound and potential identity -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {J : Measure E} [IsProbabilityMeasure J]

/-- First entrance bound for an arbitrary walk, using its finite occupation sums. -/
theorem occupation_bound (J : Measure E) [IsProbabilityMeasure J] (r : ℝ) (z : E) :
    visits J (ball z r) ≤ visits J (ball 0 (r+r)) := by
  let F := fun n => ∑ i ∈ Finset.range n, steps J i
  have recF (n : ℕ) : F (n+1) = Measure.dirac 0 + J ∗ F n := by
    induction n with
    | zero => simp [F,steps]
    | succ n ih =>
      have add (i : ℕ) : F (i+1) = F i + steps J i := Finset.sum_range_succ _ _
      rw [add (n+1),steps]
      conv => lhs; rw [ih]
      rw [add n,Measure.conv_add,add_assoc]
  let B := visits J (ball 0 (r+r))
  have le (n : ℕ) (x : E) : F n (ball x r) ≤ B := by
    induction n generalizing x with
    | zero => simp [F]
    | succ n ih =>
      by_cases h : (0:E) ∈ ball x r
      · have sub : ball x r ⊆ ball (0:E) (r+r) := by
          intro y hy
          exact lt_of_le_of_lt (dist_triangle y x 0)
            (add_lt_add (mem_ball.mp hy) (by rw [dist_comm]; exact mem_ball.mp h))
        apply (measure_mono sub).trans
        simp only [F,Measure.finset_sum_apply,B,visits,Measure.sum_apply_of_countable]
        exact ENNReal.sum_le_tsum _
      · haveI : IsFiniteMeasure (F n) := by unfold F; infer_instance
        rw [recF,Measure.add_apply,Measure.dirac_apply' _ measurableSet_ball,
          indicator_of_not_mem h,zero_add,Measure.conv,Measure.map_apply measurable_add
          measurableSet_ball,Measure.prod_apply (measurable_add measurableSet_ball)]
        apply le_trans _ (show (∫⁻ _ : E, B ∂J) ≤ B by simp)
        apply lintegral_mono
        intro y
        refine (measure_mono ?_).trans (ih (x-y))
        intro w hw
        change y+w ∈ ball x r at hw
        simp only [mem_ball,dist_eq_norm] at hw ⊢
        rwa [show w - (x-y) = y+w-x by abel]
  rw [visits,Measure.sum_apply_of_countable,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => by simpa only [F,Measure.finset_sum_apply] using le n z

variable [Nontrivial E]
theorem green_potential (hd : 2 < (Module.finrank ℝ E : ℝ))
    (ac : J ≪ volume) (ij : Isotropic J) :
    let d : ℝ := Module.finrank ℝ E
    (∀ x : E, pot (visits J) (defect d J) x = newton d x) ∧
    ∀ r : ℝ, ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z, visits J (ball z r) ≤ B := by
  let d : ℝ := Module.finrank ℝ E
  have sj := shell_from_geometry (newton_shell rfl hd) ac ij
  haveI := transient hd ac sj
  have j := build_shell hd ac sj
  refine ⟨telescope j.meas (newton_meas d) j.shell j.origin ?_,?_⟩
  · exact fun x h => drop_residual (newton_decay hd) (by simp [newton,h]) (j.cap x h)
  · intro r
    exact ⟨visits J (ball 0 (r+r)),measure_ball_lt_top,occupation_bound J r⟩
end

/-! ## General perturbations -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {J h : Measure E} [IsProbabilityMeasure J]

theorem correction_estimate [IsFiniteMeasure h] (sm : SmallChange J h) :
    newLaw J h ≤ J + cost J h ∧ J ≤ newLaw J h + cost J h := by
  let A := J ∗ h
  let C := h + A ∗ J
  let D := A+A
  let P := Measure.sum (posTerms A h C D)
  let N := Measure.sum (negTerms A h C D)
  let S := P+N
  let K := newLaw J h
  have bound : S+S ≤ J := parts_bound (A := A) (B := h) (C := C) (D := D) sm
  have sj : S ≤ J := (Measure.le_add_right le_rfl).trans bound
  have ps : P ≤ S := Measure.le_add_right le_rfl
  have ns : N ≤ S := Measure.le_add_left le_rfl
  haveI := isFiniteMeasure_of_le J (ps.trans sj)
  haveI := isFiniteMeasure_of_le J (ns.trans sj)
  have ek : K + N = J+P :=
    Measure.sub_add_cancel_of_le ((ns.trans sj).trans (Measure.le_add_right le_rfl))
  obtain ⟨ep,en⟩ := parts_rec (A := A) (B := h) (C := C) (D := D)
  have recS : S = C+D+(A+h) ∗ S := by
    change P+N = C+D+(A+h) ∗ (P+N)
    rw [Measure.add_conv,Measure.conv_add,Measure.conv_add]
    apply (congrArg₂ (· + ·) ep en).trans
    unfold P N
    ac_rfl
  have sc : S ≤ cost J h := by
    unfold cost
    rw [Measure.conv_comm h J]
    exact recS.le.trans (add_le_add (Measure.le_add_right le_rfl) (conv_le (A+h) sj))
  exact ⟨((Measure.le_add_right le_rfl).trans ek.le).trans (add_le_add le_rfl (ps.trans sc)),
    ((Measure.le_add_right le_rfl).trans ek.ge).trans (add_le_add le_rfl (ns.trans sc))⟩

theorem gaussian_floor (dim : (Module.finrank ℝ E : ℝ) = d)
    (hc : 0 < c) [IsProbabilityMeasure (law (student d a c : E → ℝ))] :
    ∃ L : ℝ, 0 < L ∧ ∀ w : E,
      1 - heatF 1 ‖w‖ ≤ L * deficit (law (student d a c)) w := by
  obtain ⟨M,mp,le⟩ := exp_poly ((d+a)/2) one_pos
  have hm : 0 < mass d 1 := by unfold mass; positivity
  have bd : law (heat 1 : E → ℝ) ≤ ENNReal.ofReal (M/c) • law (student d a c) := by
    apply law_bound (st_ct _ _ _).measurable (by positivity)
    intro x
    apply (le _ (sq_nonneg ‖x‖)).trans
    unfold student
    rw [show -((d+a)/2) = (-d-a)/2 by ring,← mul_assoc,div_mul_cancel₀ _ hc.ne']
  refine ⟨M/c/mass d 1,by positivity,?_⟩
  intro w
  let J := law (student d a c : E → ℝ)
  haveI := scaled_fin (c := ENNReal.ofReal (M/c)) ENNReal.ofReal_ne_top J
  have hi := integral_mono_measure bd (Eventually.of_forall (fun x => sub_nonneg.mpr
    (Real.cos_le_one ⟪w,x⟫))) ((integrable_const _).sub (cos_int _ (by fun_prop)))
  rw [law_integral (f := (heat 1 : E → ℝ)) (by unfold heat; fun_prop) (fun x => (Real.exp_pos _).le),
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,← deficit_integral] at hi
  have ig := heat_int (E := E) one_pos
  have ic : Integrable (fun x => heat 1 x * Real.cos ⟪w,x⟫) := by
    apply ig.mono' (Measurable.aestronglyMeasurable (by unfold heat; fun_prop))
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < heat 1 x from Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have massid := heat_formula one_pos (0:E) dim
  simp [heatF] at massid
  simp only [mul_sub,mul_one] at hi
  rw [integral_sub ig ic,heat_formula one_pos w dim,massid] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  nlinarith

variable [Nontrivial E]
theorem inverse_transience (dim : (Module.finrank ℝ E : ℝ) = d) (hc : 0 < c)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))]
    (loc : LocallyIntegrable (fun w : E => (deficit (law (student d a c)) w)⁻¹) volume) :
    IsLocallyFiniteMeasure (visits (law (student d a c : E → ℝ))) := by
  let J := law (student d a c : E → ℝ)
  obtain ⟨L,lp,le⟩ := gaussian_floor (a := a) dim hc
  let b := 1 - heatF 1 1
  have bp : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

  have hi := (loc.integrableOn_isCompact (isCompact_closedBall 0 1)).integrable_indicator
    measurableSet_closedBall
  apply transient_of_bound dim (st_iso d a c) ((hi.mul_const 2).add
    ((heat_int one_pos).mul_const (2*L/b)))
  intro w hw
  have wp := norm_pos_iff.mpr hw
  have fp : 0 < 1 - heatF 1 ‖w‖ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos wp]))
  have dp := pos_of_mul_pos_right (fp.trans_le (le w)) lp.le
  have gp : 0 < heat 1 w := Real.exp_pos _
  refine ⟨dp,?_⟩
  simp only [Pi.add_apply]
  by_cases h : w ∈ closedBall (0:E) 1
  · rw [indicator_of_mem h,add_mul,mul_right_comm _ 2,inv_mul_cancel₀ dp.ne']
    have g : heat 1 w ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right g (by norm_num)) (by positivity)
  · rw [indicator_of_not_mem h,zero_mul,zero_add,mul_assoc]
    have lw : 1 < ‖w‖ := by simpa [mem_closedBall] using h
    have lb : b ≤ L * deficit J w := by
      apply le_trans _ (le w)
      apply sub_le_sub_left
      exact Real.exp_le_exp.mpr (by nlinarith)
    apply mul_le_mul_of_nonneg_left _ gp.le
    rw [div_mul_eq_mul_div,le_div_iff₀ bp]
    change 2*b ≤ 2*L*deficit J w
    linarith
end

/-! ## Uniform perturbation theorem -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  {J h : Measure E} [IsProbabilityMeasure J]

theorem density_order {f g : E → ℝ≥0∞} (mf : Measurable f)
    (le : volume.withDensity f ≤ volume.withDensity g) : f ≤ᵐ[volume] g := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite mf
  intro s ms _
  simpa only [withDensity_apply _ ms] using le s

theorem density_error {f : E → ℝ} (mf : Measurable f) (nf : ∀ x, 0 ≤ f x)
    {K : Measure E} [IsFiniteMeasure K] (ac : K ≪ volume) (hc : 0 ≤ c)
    (u : K ≤ law f + ENNReal.ofReal c • law f) (l : law f ≤ K + ENNReal.ofReal c • law f) :
    ∀ᵐ x ∂volume, |(K.rnDeriv volume x).toReal - f x| ≤ c * f x := by
  let g := fun x => ENNReal.ofReal (f x)
  let v := ENNReal.ofReal c • g
  have mg : Measurable g := mf.ennreal_ofReal
  have eq := Measure.haveLebesgueDecomposition_add K volume
  rw [(Measure.singularPart_eq_zero K volume).mpr ac, zero_add] at eq
  have a : K.rnDeriv volume ≤ᵐ[volume] g+v := by
    apply density_order (Measure.measurable_rnDeriv _ _)
    rw [withDensity_add_left mg,← eq,withDensity_smul _ mg]
    exact u
  have b : g ≤ᵐ[volume] K.rnDeriv volume + v := by
    apply density_order mg
    rw [withDensity_add_left (Measure.measurable_rnDeriv _ _),← eq,withDensity_smul _ mg]
    exact l
  filter_upwards [a,b] with x ha hb
  have fg : g x ≠ ⊤ := ENNReal.ofReal_ne_top
  have fv : v x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fg
  have fk : K.rnDeriv volume x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fg,fv⟩) ha
  have p := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fg,fv⟩) ha
  have q := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fk,fv⟩) hb
  rw [ENNReal.toReal_add fg fv] at p
  rw [ENNReal.toReal_add fk fv] at q
  simp only [v,g,Pi.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (nf x)] at p q
  rw [abs_le]
  constructor <;> linarith

/-- Only the polynomial envelope of the two endpoint densities is needed. -/
def RapidEnvelope (f : E → ℝ) :=
  ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x, f x * (1+‖x‖^2)^n ≤ M

theorem envelope_control {f : E → ℝ} (r : RapidEnvelope f) (hc : 0 < c) (d a : ℝ) :
    Controlled (law f) (law (student d a c)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((d+a)/2)
  obtain ⟨M,mp,le⟩ := r n
  refine ⟨M/c,by positivity,law_bound (st_ct _ _ _).measurable (by positivity) ?_⟩
  intro x
  unfold student
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
  have hv : 1 ≤ 1+‖x‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  apply ((le_div_iff₀ (by positivity : 0 < (1+‖x‖^2)^n)).mpr (le x)).trans
  rw [div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by linarith)) mp.le

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem segment_le (P Q : Measure E) (ht : θ ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (1-θ) • P + ENNReal.ofReal θ • Q ≤ P + Q := by
  apply add_le_add
  · intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left (zero_le _) (ENNReal.ofReal_le_one.mpr (by linarith [ht.1]))
  · intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left (zero_le _) (ENNReal.ofReal_le_one.mpr ht.2)

variable [Nontrivial E]
/-- Lemma 3, uniformly over all isotropic probabilities bounded by the sum
of the two endpoint laws. This includes their entire convex segment. -/
theorem uniform_perturbation (dim : (Module.finrank ℝ E : ℝ) = d) (ha : 0 < a) (hc : 0 < c)
    [IsProbabilityMeasure (law (student d a c : E → ℝ))]
    (loc : LocallyIntegrable (fun w : E => (deficit (law (student d a c)) w)⁻¹) volume)
    {f g : E → ℝ} (rf : RapidEnvelope f) (rg : RapidEnvelope g) :
    let J := law (student d a c : E → ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ η : Measure E,
      IsProbabilityMeasure η → Isotropic η → η ≤ law f + law g →
      ∃ K : Measure E, IsProbabilityMeasure K ∧ K ≪ volume ∧ Isotropic K ∧
        IsLocallyFiniteMeasure (visits K) ∧ visits K = visits J + ENNReal.ofReal t • η ∧
        (∀ w, 0 < 1+t*deficit J w*probe η w ∧
          deficit K w = deficit J w / (1+t*deficit J w*probe η w)) ∧
        ∀ᵐ x ∂volume, |(K.rnDeriv volume x).toReal - student d a c x| ≤ C*t * student d a c x := by
  let J := law (student d a c : E → ℝ)
  haveI tr : IsLocallyFiniteMeasure (visits J) := inverse_transience dim hc loc
  have hd : 0 < d := by rw [← dim]; exact_mod_cast Module.finrank_pos
  have sq := st_square (E := E) hd ha hc
  have ac : J ≪ volume := withDensity_absolutelyContinuous _ _
  have ij : Isotropic J := st_iso _ _ _
  have ct := (envelope_control rf hc d a).add (envelope_control rg hc d a)
  obtain ⟨L,hL,le⟩ := ct
  haveI := scaled_fin (c := ENNReal.ofReal L) ENNReal.ofReal_ne_top J
  haveI := isFiniteMeasure_of_le _ le
  have ctl : Controlled (law f + law g) J := ⟨L,hL,le⟩
  obtain ⟨C,hC,bd⟩ := cost_control ctl sq
  refine ⟨C,hC,?_⟩
  filter_upwards [small_uniform ctl sq,Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with t ok ht
  intro η prob iη eη
  let M := ENNReal.ofReal t • η
  let K := newLaw J M
  haveI fm : IsFiniteMeasure M := scaled_fin ENNReal.ofReal_ne_top η
  have im : Isotropic M := by intro e; rw [show M = _ from rfl,Measure.map_smul,iη e]
  have sm : SmallChange J M := ok M fm (smul_mono _ eη)
  have fj : moment (a/2) J ≠ ⊤ := st_moment dim
    (by rw [← dim]; exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos))
    (by linarith) (by linarith) hc
  obtain ⟨pk,ak,ik,_,tk,sh⟩ := shift_law ac ij im fj sm
  refine ⟨K,pk,ak,ik,tk,sh,?_,?_⟩
  · intro w
    have dp : 0 < 1 + t*deficit J w*probe η w := by
      rw [mul_assoc]
      apply lt_trans (by norm_num : (0:ℝ)<1/2)
      apply denom_lower (by rw [abs_of_pos ht.1]; exact ht.2)
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (probe_bound η w)).trans
      rw [abs_of_nonneg (deficit_nn _ _)]
      unfold deficit
      linarith [(abs_le.mp (probe_bound J w)).1]
    have r : t*deficit J w*probe η w = deficit J w * probe M w := by
      unfold M probe
      rw [integral_smul_measure,ENNReal.toReal_ofReal ht.1.le,smul_eq_mul]
      ring
    rw [r] at dp ⊢
    exact ⟨dp,deficit_shift ij im (construct_law sm).2.2.2.1 w dp⟩
  · have pt := ht.1
    haveI := scaled_fin (c := ENNReal.ofReal t) ENNReal.ofReal_ne_top (law f + law g)
    have cost_le : cost J M ≤ ENNReal.ofReal (C*t) • J := by
      apply (cost_mono (smul_mono _ eη)).trans
      rw [cost_scale,mul_comm C,ENNReal.ofReal_mul pt.le,mul_smul]
      exact smul_mono _ bd
    obtain ⟨u,l⟩ := correction_estimate sm
    exact density_error (st_ct _ _ _).measurable (fun x => (st_pos hc _ _ x).le) ak
      (mul_pos hC pt).le (u.trans (add_le_add le_rfl cost_le)) (l.trans (add_le_add le_rfl cost_le))
end

/-! ## Sharp threshold -/

section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {d a p c R t θ b : ℝ}
  [Nontrivial E]

/-- The exact threshold, with both directions quantified over the same class of laws.
Transience is a conclusion above the threshold. -/
theorem sharp_threshold (hp : 0 < p) (hpd : p < (Module.finrank ℝ E : ℝ)) (h2 : p < 2) :
    4 ≤ (Module.finrank ℝ E : ℝ) + p ↔
      ∀ J K : Measure E, IsProbabilityMeasure J → IsProbabilityMeasure K →
        J ≪ volume → K ≪ volume → Isotropic J → Isotropic K → J ≠ K →
        moment p J ≠ ⊤ → moment p K ≠ ⊤ →
        IsLocallyFiniteMeasure (visits J) ∧ IsLocallyFiniteMeasure (visits K) ∧
        (Dom (visits J) (visits K) → moment p J < moment p K) := by
  constructor
  · intro threshold J K pj pk aj ak ij ik ne fj _
    exact green_domination hp h2 threshold aj ak ij ik ne fj
  · intro universal
    by_contra! hs
    obtain ⟨J,K,_,⟨pj,aj,ij,fj,_⟩,⟨⟨pk,ak,ik,fk,_⟩,ne,f,_,_,_,sh⟩,_,eq,_⟩ :=
      subcritical hp hpd hs
    have dom : Dom (visits K) (visits J) := by
      rw [sh]
      exact fun s _ _ => (Measure.le_add_right (le_refl (visits J))) s
    exact (universal K J pk pj ak aj ik ij ne fk fj).2.2 dom |>.ne eq
end

end Green
end

/-! # Correspondence with the manuscript
An independent statement layer on real coordinate spaces. Positions append a step
on the right. Moments use real integrals with integrability established separately.
The first argument of Orders and Gains is always the dominating walk.
-/
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Manuscript

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {p : ℝ} {J K : Measure (Space d)}

def positions (J : Measure (Space d)) : ℕ → Measure (Space d)
  | 0 => Measure.dirac 0
  | n+1 => positions J n ∗ J

def H (J : Measure (Space d)) := Measure.sum (positions J)
def M (p : ℝ) (J : Measure (Space d)) := ∫ x, ‖x‖ ^ p ∂J
def Orders (J K : Measure (Space d)) :=
  ∀ S : Set (Space d), MeasurableSet S → Bornology.IsBounded S → H K S ≤ H J S

structure StepLaw (p : ℝ) (J : Measure (Space d)) : Prop where
  prob : IsProbabilityMeasure J
  density : J ≪ volume
  symmetry : ∀ U : Space d ≃ₗᵢ[ℝ] Space d, J.map U = J
  finite : Integrable (fun x => ‖x‖ ^ p) J

theorem same_H (pr : IsProbabilityMeasure J) : H J = Green.visits J := by
  have eq : ∀ n, positions J n = Green.steps J n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [positions,Green.steps,ih,Measure.conv_comm]
  exact congrArg Measure.sum (funext eq)

theorem finite_iff : Integrable (fun x => ‖x‖ ^ p) J ↔ Green.moment p J ≠ ⊤ := by
  have nn : 0 ≤ᵐ[J] (fun x => ‖x‖ ^ p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  unfold Green.moment Green.radiusPower
  rw [← lt_top_iff_ne_top,← hasFiniteIntegral_iff_ofReal nn]
  exact ⟨fun h => h.2,fun h => ⟨Measurable.aestronglyMeasurable (by fun_prop),h⟩⟩

theorem same_M (j : StepLaw p J) : M p J = (Green.moment p J).toReal := by
  have nn : 0 ≤ᵐ[J] (fun x => ‖x‖ ^ p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  unfold Green.moment Green.radiusPower
  rw [← ofReal_integral_eq_lintegral_ofReal j.finite nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae nn)]
  rfl

theorem order_iff (j : IsProbabilityMeasure J) (k : IsProbabilityMeasure K) :
    Orders J K ↔ Green.Dom (Green.visits J) (Green.visits K) := by
  unfold Orders
  rw [same_H j,same_H k]
  rfl

theorem of_admissible (h : Green.Admissible p J) :
    StepLaw p J ∧ IsLocallyFiniteMeasure (H J) := by
  obtain ⟨pr,ac,iso,fin,tr⟩ := h
  exact ⟨⟨pr,ac,iso,finite_iff.mpr fin⟩,by rw [same_H pr]; exact tr⟩

variable [NeZero d]

theorem theorem_1_i (hp : 0 < p) (hp' : p < min (d : ℝ) 2) (hd : 4 ≤ (d : ℝ) + p)
    (j : StepLaw p J) (k : StepLaw p K) (ne : J ≠ K) :
    IsLocallyFiniteMeasure (H J) ∧ IsLocallyFiniteMeasure (H K) ∧
    (Orders J K → M p J < M p K) := by
  haveI := j.prob
  haveI := k.prob
  have h := Green.green_domination hp (lt_min_iff.mp hp').2
    (by simpa only [Space,finrank_euclideanSpace_fin] using hd)
    j.density k.density j.symmetry k.symmetry ne (finite_iff.mp j.finite)
  rw [same_H j.prob,same_H k.prob,order_iff j.prob k.prob,same_M j,same_M k,
    ENNReal.toReal_lt_toReal (finite_iff.mp j.finite) (finite_iff.mp k.finite)]
  exact h

/-- Explicit increment, written in the coordinates and scale of Section 5. -/
def increment (R t θ : ℝ) (x : Space d) :=
  t * (Real.exp (-‖x‖^2 / (2*R^2)) / (2 * Real.pi * R^2)^((d:ℝ)/2)) *
    (1-θ+θ*‖x‖^2/((d:ℝ)*R^2))

omit [NeZero d] in
theorem same_increment (R t θ : ℝ) :
    (increment R t θ : Space d → ℝ) = Green.bump (d:ℝ) R t θ := by
  funext x
  unfold increment Green.bump Green.tilted Green.rate Green.mass Green.heat
  rw [show Real.pi / (1 / (2*R^2)) = 2 * Real.pi * R^2 by
      simp only [div_eq_mul_inv,one_mul,inv_inv]; ring,
      show -(1 / (2*R^2))*‖x‖^2 = -‖x‖^2 / (2*R^2) by simp only [div_eq_mul_inv]; ring,
      show θ*2*(1/(2*R^2))/(d:ℝ)*‖x‖^2 = θ*‖x‖^2/((d:ℝ)*R^2) by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  ring

def Gains (p : ℝ) (J K : Measure (Space d)) (f : Space d → ℝ) :=
  StepLaw p J ∧ IsLocallyFiniteMeasure (H J) ∧ J ≠ K ∧ Orders J K ∧
  ContDiff ℝ ∞ f ∧ Integrable f ∧ (∀ x, 0 < f x) ∧
  H J = H K + volume.withDensity (fun x => ENNReal.ofReal (f x))

omit [NeZero d] in
theorem gains_of_add {f : Space d → ℝ} (pr : IsProbabilityMeasure K)
    (j : Green.Admissible p J) (ne : J ≠ K)
    (hs : ContDiff ℝ ∞ f) (hi : Integrable f) (pos : ∀ x, 0 < f x)
    (add : Green.visits J = Green.visits K + Green.law f) : Gains p J K f := by
  obtain ⟨sj,tj⟩ := of_admissible j
  refine ⟨sj,tj,ne,?_,hs,hi,pos,?_⟩
  · rw [order_iff sj.prob pr,add]
    exact fun s _ _ => (Measure.le_add_right (le_refl (Green.visits K))) s
  · rw [same_H sj.prob,same_H pr]
    exact add

theorem theorem_1_ii (hp : 0 < p) (_hp' : p < min (d:ℝ) 2) (hd : (d:ℝ)+p < 4) :
    ∃ (J₁ J₂ J₃ : Measure (Space d)) (R t θ ψ : ℝ), 0 < R ∧ 0 < t ∧
      θ ∈ Ioo (0:ℝ) 1 ∧ ψ ∈ Ioo (0:ℝ) 1 ∧
      StepLaw p J₂ ∧ IsLocallyFiniteMeasure (H J₂) ∧
      Gains p J₁ J₂ (increment R t θ) ∧ M p J₁ = M p J₂ ∧
      Gains p J₃ J₂ (increment R t ψ) ∧ M p J₃ > M p J₂ := by
  obtain ⟨B,A,C,hb,ha,hc,eq,lt,R,t,θ,ψ,hr,ht,hθ,hψ,ea,ec⟩ :=
    Green.subcritical_tilts (E := Space d) hp
      (by simpa only [Space,finrank_euclideanSpace_fin] using (lt_min_iff.mp _hp').1)
      (by simpa only [Space,finrank_euclideanSpace_fin] using hd)
  obtain ⟨sb,tb⟩ := of_admissible hb
  have sa := (of_admissible ha.1).1
  have sc := (of_admissible hc.1).1
  have dp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have de : (Module.finrank ℝ (Space d):ℝ) = d := by simp [Space]
  rw [de] at ea ec
  refine ⟨A,B,C,R,t,θ,ψ,hr,ht,hθ,hψ,sb,tb,?_,?_,?_,?_⟩
  · rw [same_increment]
    exact gains_of_add sb.prob ha.1 ha.2.1 (Green.bump_smooth _ _ _ _)
      (Green.bump_int hr _ _ _) (Green.bump_pos dp hr ht hθ) ea
  · rw [same_M sa,same_M sb,eq]
  · rw [same_increment]
    exact gains_of_add sb.prob hc.1 hc.2.1 (Green.bump_smooth _ _ _ _)
      (Green.bump_int hr _ _ _) (Green.bump_pos dp hr ht hψ) ec
  · rw [same_M sc,same_M sb]
    exact (ENNReal.toReal_lt_toReal hb.2.2.2.1 hc.1.2.2.2.1).mpr lt

/-- Normalization used for the Newton kernel in the manuscript. -/
def cNewton (d : ℕ) :=
  ENNReal.ofReal (1 / (((d:ℝ)-2) * Green.area (volume : Measure (Space d))))

theorem lemma_2 (hd : 3 ≤ d) (prob : IsProbabilityMeasure J) (ac : J ≪ volume)
    (ij : Green.Isotropic J) :
    (∀ x : Space d, x ≠ 0 →
      (∫⁻ y, cNewton d * Green.defect (d:ℝ) J (x-y) ∂H J) =
        cNewton d * ENNReal.ofReal (‖x‖ ^ (2-(d:ℝ)))) ∧
    ∀ r : ℝ, 0 < r → ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z, H J (ball z r) ≤ B := by
  have dim : (Module.finrank ℝ (Space d):ℝ) = d := by simp [Space]
  have hp : 2 < (d:ℝ) := by exact_mod_cast (show 2 < d from hd)
  have t := Green.green_potential (dim.symm ▸ hp : 2 < (Module.finrank ℝ (Space d):ℝ)) ac ij
  dsimp only at t
  rw [dim] at t
  have i : Green.Isotropic (Green.visits J) := Green.Isotropic.sum (Green.iso_steps ij)
  let e := LinearIsometryEquiv.neg ℝ (E := Space d)
  have mp : MeasurePreserving e (Green.visits J) (Green.visits J) :=
    ⟨e.continuous.measurable,i e⟩
  have md := (Green.build_shell hp ac (Green.shell_from_geometry
    (Green.newton_shell dim hp) ac ij)).meas
  rw [same_H prob]
  refine ⟨?_,fun r _ => t.2 r⟩
  intro x hx
  have tr := mp.lintegral_comp (f := fun y => Green.defect (d:ℝ) J (y+x)) (by fun_prop)
  change (∫⁻ y, Green.defect (d:ℝ) J (-y+x) ∂Green.visits J) =
    Green.pot (Green.visits J) (Green.defect (d:ℝ) J) x at tr
  rw [lintegral_const_mul' _ _ (show cNewton d ≠ ⊤ from ENNReal.ofReal_ne_top)]
  simp_rw [sub_eq_add_neg,add_comm x]
  rw [tr,t.1,Green.newton,if_neg hx,sub_eq_add_neg]

/-- Rapid decrease of values suffices for the convex family. -/
structure Endpoint (f : Space d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  measurable : Measurable f
  radial : ∀ x y, ‖x‖ = ‖y‖ → f x = f y
  prob : IsProbabilityMeasure (Green.law f)
  decay : ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x, f x * (1+‖x‖^2)^n ≤ M

def mixture (f g : Space d → ℝ) (s : ℝ) :=
  ENNReal.ofReal (1-s) • Green.law f + ENNReal.ofReal s • Green.law g

theorem lemma_3 {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    [IsProbabilityMeasure (Green.law (Green.student d a c : Space d → ℝ))]
    (loc : LocallyIntegrable (fun w : Space d =>
      (Green.deficit (Green.law (Green.student d a c)) w)⁻¹) volume)
    {f g : Space d → ℝ} (hf : Endpoint f) (hg : Endpoint g) :
    let B := Green.law (Green.student d a c : Space d → ℝ)
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ t ∈ Ioo (0:ℝ) ε, ∀ s ∈ Icc (0:ℝ) 1,
      let η := mixture f g s
      ∃ A : Measure (Space d), IsProbabilityMeasure A ∧ A ≪ volume ∧ Green.Isotropic A ∧
        IsLocallyFiniteMeasure (H A) ∧ H A = H B + ENNReal.ofReal t • η ∧
        (∀ w, 0 < 1+t*Green.deficit B w*Green.probe η w ∧
          Green.deficit A w = Green.deficit B w / (1+t*Green.deficit B w*Green.probe η w)) ∧
        ∀ᵐ x ∂volume, |(A.rnDeriv volume x).toReal - Green.student d a c x| ≤
          C*t * Green.student d a c x := by
  have dim : (Module.finrank ℝ (Space d):ℝ) = d := by simp [Space]
  obtain ⟨C,cp,h⟩ := Green.uniform_perturbation dim ha hc loc hf.decay hg.decay
  obtain ⟨ε,ep,hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨C,ε,cp,ep,?_⟩
  intro t ht s hs
  haveI := hf.prob
  haveI := hg.prob
  have pr : IsProbabilityMeasure (mixture f g s) := by
    constructor
    rw [mixture,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      smul_eq_mul,smul_eq_mul,measure_univ,measure_univ,mul_one,mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hs.2) hs.1,sub_add_cancel,ENNReal.ofReal_one]
  have iso : Green.Isotropic (mixture f g s) := by
    intro e
    rw [mixture,Measure.map_add _ _ e.continuous.measurable,Measure.map_smul,
      Measure.map_smul,Green.law_iso hf.measurable hf.radial e,
      Green.law_iso hg.measurable hg.radial e]
  obtain ⟨A,pa,ac,i,tr,sh,fo,err⟩ := hε ht _ pr iso (Green.segment_le _ _ hs)
  refine ⟨A,pa,ac,i,?_,?_,fo,err⟩
  · rw [same_H pa]; exact tr
  · rw [same_H pa,same_H (by infer_instance)]; exact sh

def MoreOnShell (J K : Measure (Space d)) :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
    H K {x | a < ‖x‖ ∧ ‖x‖ ≤ b} < H J {x | a < ‖x‖ ∧ ‖x‖ ≤ b}

theorem corollary_4_shells (hd : 3 ≤ d) (j : StepLaw 1 J) (k : StepLaw 1 K)
    (ne : J ≠ K) (eq : M 1 J = M 1 K) : MoreOnShell J K ∧ MoreOnShell K J := by
  haveI := j.prob
  haveI := k.prob
  have dim : 3 ≤ (Module.finrank ℝ (Space d):ℝ) := by
    simp only [Space,finrank_euclideanSpace_fin]; exact_mod_cast hd
  rw [same_M j,same_M k,ENNReal.toReal_eq_toReal_iff'
    (finite_iff.mp j.finite) (finite_iff.mp k.finite)] at eq
  unfold MoreOnShell
  rw [same_H j.prob,same_H k.prob]
  exact Green.opposite_shells dim j.density k.density j.symmetry k.symmetry ne
    (finite_iff.mp j.finite) eq

structure VisitDensity (J : Measure (Space d)) (g : ℝ → ℝ) : Prop where
  nonnegative : ∀ r > 0, 0 ≤ g r
  smooth : ContDiffOn ℝ 1 g (Ioi 0)
  mass : ∀ S : Set (Space d), MeasurableSet S → H J S = Measure.dirac (0:Space d) S +
    ∫⁻ x in S, ENNReal.ofReal (g ‖x‖)

theorem corollary_4_derivatives (hd : 3 ≤ d) (j : StepLaw 1 J) (k : StepLaw 1 K)
    (ne : J ≠ K) (eq : M 1 J = M 1 K)
    {f g : ℝ → ℝ} (hf : VisitDensity J f) (hg : VisitDensity K g)
    (lim : Tendsto (f-g) atTop (𝓝 0)) :
    (∃ r > 0, -deriv f r > -deriv g r) ∧ (∃ r > 0, -deriv f r < -deriv g r) ∧
    (∃ r > 0, -deriv f r = -deriv g r) := by
  haveI := j.prob
  haveI := k.prob
  have dim : 3 ≤ (Module.finrank ℝ (Space d):ℝ) := by
    simp only [Space,finrank_euclideanSpace_fin]; exact_mod_cast hd
  rw [same_M j,same_M k,ENNReal.toReal_eq_toReal_iff'
    (finite_iff.mp j.finite) (finite_iff.mp k.finite)] at eq
  have cf : Green.Profile volume (Green.visits J) f := by rw [← same_H j.prob]; exact hf.mass
  have cg : Green.Profile volume (Green.visits K) g := by rw [← same_H k.prob]; exact hg.mass
  apply Green.mean_force_crossing dim j.density k.density j.symmetry k.symmetry ne
    (finite_iff.mp j.finite) eq cf cg _ _ _ lim
  · exact fun x hx => (hf.smooth.differentiableOn le_rfl x hx).differentiableAt (Ioi_mem_nhds hx)
  · exact fun x hx => (hg.smooth.differentiableOn le_rfl x hx).differentiableAt (Ioi_mem_nhds hx)
  · have h := (hf.smooth.sub hg.smooth).continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl
    exact h.congr (fun x hx => (derivWithin_of_isOpen isOpen_Ioi hx).symm)

theorem proposition_5 (hd : 3 ≤ d) (j : StepLaw 2 J) (k : StepLaw 2 K)
    (dom : Orders J K) : M 2 J ≤ M 2 K := by
  haveI := j.prob
  haveI := k.prob
  have dim : 3 ≤ (Module.finrank ℝ (Space d):ℝ) := by
    simp only [Space,finrank_euclideanSpace_fin]; exact_mod_cast hd
  rw [same_M j,same_M k,ENNReal.toReal_le_toReal (finite_iff.mp j.finite) (finite_iff.mp k.finite)]
  exact Green.second_moment_domination dim j.density k.density j.symmetry k.symmetry
    (finite_iff.mp j.finite) (finite_iff.mp k.finite) ((order_iff j.prob k.prob).mp dom)

theorem proposition_5_equality (hd : 3 ≤ d) :
    ∃ (J₁ J₂ : Measure (Space d)) (f : Space d → ℝ), StepLaw 2 J₂ ∧
      IsLocallyFiniteMeasure (H J₂) ∧ Gains 2 J₁ J₂ f ∧ M 2 J₁ = M 2 J₂ := by
  have dim : 3 ≤ (Module.finrank ℝ (Space d):ℝ) := by
    simp only [Space,finrank_euclideanSpace_fin]; exact_mod_cast hd
  obtain ⟨B,A,hb,⟨ha,ne,f,hs,hi,hp,eq⟩,me⟩ := Green.endpoint_equality dim
  obtain ⟨sb,tb⟩ := of_admissible hb
  exact ⟨A,B,f,sb,tb,gains_of_add sb.prob ha ne hs hi hp eq,
    by rw [same_M (of_admissible ha).1,same_M sb,me]⟩

theorem normalization_positive (hd : 3 ≤ d) : 0 < cNewton d := by
  have hp : 2 < (d:ℝ) := by exact_mod_cast (show 2 < d from hd)
  exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (mul_pos (sub_pos.mpr hp) (Green.area_pos _)))

/-- A standard integral against x-y gives the original potential defect. -/
theorem shell_defect (hd : 3 ≤ d) (prob : IsProbabilityMeasure J) (ac : J ≪ volume)
    (ij : Green.Isotropic J) (x : Space d) (hx : x ≠ 0) :
    Green.defect (d:ℝ) J x =
      ENNReal.ofReal (‖x‖ ^ (2-(d:ℝ))) - ∫⁻ y, Green.newton d (x-y) ∂J := by
  have dim : (Module.finrank ℝ (Space d):ℝ) = d := by simp [Space]
  have hp : 2 < (d:ℝ) := by exact_mod_cast (show 2 < d from hd)
  have sh := (Green.build_shell hp ac (Green.shell_from_geometry
    (Green.newton_shell dim hp) ac ij)).shell x
  let e := LinearIsometryEquiv.neg ℝ (E := Space d)
  have mp : MeasurePreserving e J J := ⟨e.continuous.measurable,ij e⟩
  have md := Green.newton_meas (E := Space d) d
  have tr := mp.lintegral_comp (f := fun y => Green.newton d (y+x)) (by fun_prop)
  change (∫⁻ y, Green.newton d (-y+x) ∂J) = Green.pot J (Green.newton d) x at tr
  rw [Green.newton,if_neg hx] at sh
  have fin : Green.pot J (Green.newton d) x ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    exact (le_add_left le_rfl).trans sh.le
  simp_rw [show ∀ y : Space d, x-y = -y+x from fun y => by abel]
  rw [tr,← sh,ENNReal.add_sub_cancel_right fin]

omit [NeZero d] in
theorem mixture_density {f g : Space d → ℝ} (hf : Endpoint f) (hg : Endpoint g)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    mixture f g s = Green.law (fun x => (1-s)*f x + s*g x) := by
  unfold mixture Green.law
  rw [← withDensity_smul _ hf.measurable.ennreal_ofReal,
    ← withDensity_smul _ hg.measurable.ennreal_ofReal,
    ← withDensity_add_left (hf.measurable.ennreal_ofReal.const_smul _)]
  congr 1
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hs.2) (hf.nonneg x))
      (mul_nonneg hs.1 (hg.nonneg x)),
    ENNReal.ofReal_mul (sub_nonneg.mpr hs.2),ENNReal.ofReal_mul hs.1]

/-- Characterization directly in the transient class. -/
theorem threshold (hp : 0 < p) (hp' : p < min (d:ℝ) 2) :
    4 ≤ (d:ℝ) + p ↔ ∀ J K : Measure (Space d), StepLaw p J → StepLaw p K → J ≠ K →
      IsLocallyFiniteMeasure (H J) → IsLocallyFiniteMeasure (H K) →
      Orders J K → M p J < M p K := by
  constructor
  · intro hd J K j k ne _ _
    exact (theorem_1_i hp hp' hd j k ne).2.2
  · intro comp
    by_contra! low
    obtain ⟨A,B,_,_,_,_,_,_,_,_,_,sb,tb,⟨sa,ta,ne,dom,_⟩,eq,_⟩ :=
      theorem_1_ii hp hp' low
    exact (comp A B sa sb ne ta tb dom).ne eq
end Manuscript
end
