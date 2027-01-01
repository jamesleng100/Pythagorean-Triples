import Pythagorean.FHListBound
import Pythagorean.FHLaw

/-!
# An integrable error bound simultaneous over every long prefix
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

open MeasureTheory

/-- Because each coordinate may choose its own length, the bound also holds
after taking the supremum separately in each summand. -/
theorem sum_sup_le {ι α : Type*} [Nonempty α] (I : Finset ι) (F : ι → α → ℝ) {b : ℝ}
    (h : ∀ X : ι → α, (∑ i ∈ I, F i (X i)) ≤ b) :
    (∑ i ∈ I, ⨆ x, F i x) ≤ b := by
  classical
  induction I using Finset.induction_on generalizing b with
  | empty =>
    simpa only [sum_empty] using h (fun _ => Classical.arbitrary α)
  | @insert a S ha ih =>
    rw [sum_insert ha,← le_sub_iff_add_le]
    refine ciSup_le fun x => ?_
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro X
    rw [le_sub_iff_add_le,add_comm]
    have he := h (Function.update X a x)
    rw [sum_insert ha,Function.update_self] at he
    refine le_trans (le_of_eq (congrArg (F a x + ·) ?_)) he
    exact sum_congr rfl fun i hi => by
      have hne : i ≠ a := fun e => ha (e ▸ hi)
      rw [Function.update_of_ne hne]

instance : Countable Prefix := by
  apply Function.Injective.countable (f := fun X : Prefix => (X.M,X.N))
  rintro ⟨m,n,_,_⟩ ⟨m',n',_,_⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

abbrev Long (L : ℕ) := {X : Prefix // L ≤ X.N}

theorem long_nonempty (L : ℕ) : Nonempty (Long L) := by
  obtain ⟨M,hm,hp⟩ := Nat.exists_infinite_primes L
  exact ⟨⟨⟨M,L,hp,hm⟩,le_rfl⟩⟩

def maximal (s : Stage) (L : ℕ) (f : ℕ → ℂ) :=
  ⨆ X : Long L, charge s X.val f

variable {s : Stage} {B : ℕ} {f : ℕ → ℂ}

theorem charge_bounds (hs : s.size ≤ B) (hf : Multiplicative f) (X : Long (2*B)) :
    0 ≤ charge s X.val f ∧ charge s X.val f ≤ 2 := by
  have hm := s.fits ((Nat.mul_le_mul_left 2 hs).trans (X.property.trans X.val.le))
  exact ⟨avg_nonneg (fun _ => norm_nonneg _),avg_le (s.gap_bounded hm X.val.le hf)⟩

theorem majorizes (hs : s.size ≤ B) (hf : Multiplicative f) (X : Prefix) (hx : 2*B ≤ X.N) :
    charge s X f ≤ maximal s (2*B) f := by
  refine le_ciSup (f := fun Y : Long (2*B) => charge s Y.val f) ?_ ⟨X,hx⟩
  exact ⟨2,by rintro _ ⟨Y,rfl⟩; exact (charge_bounds hs hf Y).2⟩

universe u
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ensemble Ω)

theorem maximal_integrable (hs : s.size ≤ B) :
    Integrable (fun ω => maximal s (2*B) (F.value ω)) μ := by
  have hn := long_nonempty (2*B)
  have hm : Measurable (fun ω => maximal s (2*B) (F.value ω)) := by
    refine Measurable.iSup (f := fun X : Long (2*B) => fun ω =>
      charge s X.val (F.value ω)) fun X => ?_
    unfold charge l1 avg Stage.gap Error
    simp only [Pi.sub_apply]
    exact (Finset.measurable_fun_sum _ (fun x _ => ((F.meas s.T X.val.N x).sub
      (F.meas s.P X.val.N x)).norm)).div_const _
  refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  obtain ⟨X⟩ := hn
  have hp := (charge_bounds hs (F.law ω) X).1.trans (majorizes hs (F.law ω) X.val X.property)
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  have : Nonempty (Long (2*B)) := ⟨X⟩
  exact ciSup_le fun Y => (charge_bounds hs (F.law ω) Y).2

theorem Cheap.maximal {I : Finset Stage} {ε : ℝ} (hc : Cheap I (2*B) ε) (hi : I.Nonempty)
    (hb : ∀ s ∈ I, s.size ≤ B) :
    ∃ s ∈ I, (∫ ω, Fixed.maximal s (2*B) (F.value ω) ∂μ) ≤ ε := by
  have : Nonempty (Long (2*B)) := long_nonempty _
  let W := fun s ω => Fixed.maximal s (2*B) (F.value ω)
  have hw (s) (hs : s ∈ I) : Integrable (W s) μ := maximal_integrable μ F (hb s hs)
  have ht (ω : Ω) : (∑ s ∈ I, W s ω) ≤ I.card * ε :=
    sum_sup_le I (fun s (X : Long (2*B)) => charge s X.val (F.value ω))
      (fun X => hc (fun s => (X s).val) (fun s _ => (X s).property) _ (F.law ω))
  have ha := integral_mono (integrable_finsetSum I hw) (integrable_const (I.card*ε)) ht
  rw [integral_finsetSum I hw,integral_const,probReal_univ,one_smul] at ha
  by_contra! h
  have hu := Finset.sum_lt_sum_of_nonempty hi h
  rw [sum_const,nsmul_eq_mul] at hu
  exact hu.not_ge ha

end Fixed

end Pythagorean.Cube.FH
