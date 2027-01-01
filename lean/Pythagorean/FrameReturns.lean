import Pythagorean.SatingObject
import Pythagorean.CountingChoose

/-!
# Return times in an ergodic multiplicative system
-/

noncomputable section

namespace Pythagorean.Frames

open MeasureTheory Filter Set Sating
open scoped ENNReal

variable {A : System}


variable {B : Set A.X}

theorem returns (hB : MeasurableSet B) (hb : A.μ B ≠ 0) :
    ∀ᵐ x ∂A.μ, ∃ q, A.T.T q x ∈ B := by
  let S := ⋃ q, A.T.T q ⁻¹' B
  have hS : MeasurableSet S := MeasurableSet.iUnion fun q => (A.T.preserves q).measurable hB
  have he (r : D) : A.T.T r ⁻¹' S = S := by
    ext x
    simp only [S,mem_preimage,mem_iUnion,← A.T.mul]
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q*r,hq⟩
    rintro ⟨q,hq⟩
    exact ⟨q*r⁻¹,by rwa [inv_mul_cancel_right]⟩
  have ht : A.μ Sᶜ = 0 := by
    refine (A.ergodic S hS fun r => EventuallyEq.of_eq (he r)).resolve_left ?_
    intro h
    apply hb
    exact measure_mono_null (fun x hx => mem_iUnion.mpr ⟨1,by simpa [A.T.one] using hx⟩) h
  have hh : ∀ᵐ x ∂A.μ, x ∈ S := ae_iff.mpr ht
  exact hh.mono fun x hx => mem_iUnion.mp hx

theorem timing (hB : MeasurableSet[A.U] B) (hb : A.μ B ≠ 0) :
    ∃ (q : ℕ → D) (n : A.X → ℕ), Measurable[A.U,inferInstance] n ∧
      ∀ᵐ x ∂A.μ, A.T.T (q (n x)) x ∈ B := by
  obtain ⟨q,hq⟩ := exists_surjective_nat D
  let p (x : A.X) (n : ℕ) := A.T.T (q n) x ∈ B
  refine ⟨q,fun x => Enumeration.firstHit (p x),?_,?_⟩
  · letI : MeasurableSpace A.X := A.U
    exact Enumeration.firstHit_meas (p := p) fun n => A.closed.2.1 (q n) _ hB
  filter_upwards [returns (A.closed.1 _ hB) hb] with x hx
  obtain ⟨t,ht⟩ := hx
  obtain ⟨i,rfl⟩ := hq t
  exact Enumeration.firstHit_spec (p := p x) ⟨i,ht⟩

theorem choose_time {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) {n : X → ℕ} (hn : Measurable n) :
    Measurable (fun x => f (n x) x) := by
  have ht : Measurable (fun z : X × ℕ => f z.2 z.1) := measurable_from_prod_countable_left hf
  exact ht.comp (measurable_id.prodMk hn)

theorem more_than_half (hB : MeasurableSet B) (hb : A.μ B ≠ 0) :
    ∃ F : Finset D, (1:ℝ)/2 < A.μ.real (⋃ q ∈ F, A.T.T q ⁻¹' B) := by
  let S (F : Finset D) := ⋃ q ∈ F, A.T.T q ⁻¹' B
  have hm : Monotone S := by
    intro F G h x hx
    obtain ⟨q,hq,ht⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨q,h hq,ht⟩
  have hh : ∀ᵐ x ∂A.μ, x ∈ ⋃ F, S F := by
    filter_upwards [returns hB hb] with x hx
    obtain ⟨q,hq⟩ := hx
    exact mem_iUnion.mpr ⟨{q},mem_iUnion₂.mpr ⟨q,by simp,hq⟩⟩
  have he : A.μ (⋃ F, S F) = 1 := by
    rw [measure_congr (show (⋃ F, S F) =ᵐ[A.μ] univ from
      hh.mono fun _ h => propext (iff_of_true h trivial)),measure_univ]
  rw [hm.measure_iUnion] at he
  have ht : ENNReal.ofReal (1/2) < ⨆ F, A.μ (S F) := by rw [he]; norm_num
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp ht
  exact ⟨F,(ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).mp hF⟩

theorem two_visits (hB : MeasurableSet B) (hb : (1:ℝ)/2 < A.μ.real B)
    (q : D) {p : A.X → Prop} (hp : ∀ᵐ x ∂A.μ, p x) :
    ∃ x, p x ∧ x ∈ B ∧ A.T.T q x ∈ B := by
  have he : A.μ.real (A.T.T q ⁻¹' B) = A.μ.real B :=
    congrArg ENNReal.toReal ((A.T.preserves q).measure_preimage hB.nullMeasurableSet)
  have hi := measureReal_union_add_inter (μ := A.μ) (s := B) ((A.T.preserves q).measurable hB)
  have hu := measureReal_mono (μ := A.μ) (subset_univ (B ∪ A.T.T q ⁻¹' B))
  rw [probReal_univ] at hu
  by_contra! hn
  have hz : A.μ (B ∩ A.T.T q ⁻¹' B) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hp.mono fun x hx ht => hn x hx ht.1 ht.2)
  have hz' : A.μ.real (B ∩ A.T.T q ⁻¹' B) = 0 := by simp [Measure.real,hz]
  linarith

end Pythagorean.Frames

