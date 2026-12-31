import Pythagorean.PrincipalInputs
import Pythagorean.SparseUnion

/-!
# Atom extraction for varying quotients

A constant rational represents the same limiting label precisely when
it represents the same label on a set in the ultrafilter. No topology
on the changing groups is needed.
-/

noncomputable section

namespace Pythagorean.Principal

open Filter Set PrimeScale Sieve Concentration
open scoped Classical

variable {ι : Type} (P : Ultrafilter ι) (H : ι → Subgroup D)

def limitGroup : Subgroup D where
  carrier := {x | ∀ᶠ i in (P : Filter ι), x ∈ H i}
  one_mem' := Eventually.of_forall fun i => (H i).one_mem
  mul_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun i hi => (H i).mul_mem hi.1 hi.2
  inv_mem' := by
    intro a ha
    exact Eventually.mono ha fun i hi => (H i).inv_mem hi

def limitMap := QuotientGroup.mk' (limitGroup P H)

theorem limit_same (x y : D) :
    limitMap P H x = limitMap P H y ↔ ∀ᶠ i in (P : Filter ι), Same (H i) x y := by
  rw [← div_eq_one,← map_div]
  exact QuotientGroup.eq_one_iff _

def recordAt (i : ι) : D →* (∀ j, D ⧸ H j) where
  toFun q j := if j = i then QuotientGroup.mk' (H j) q else 1
  map_one' := by funext j; simp
  map_mul' _ _ := by
    funext j
    by_cases h : j = i <;> simp [h]

theorem record_same (i : ι) (x y : D) : recordAt H i x = recordAt H i y ↔ Same (H i) x y := by
  have hh : QuotientGroup.mk' (H i) x = QuotientGroup.mk' (H i) y ↔ Same (H i) x y := by
    rw [← div_eq_one,← map_div]
    exact QuotientGroup.eq_one_iff _
  rw [← hh]
  constructor
  · intro he
    simpa [recordAt] using congrFun he i
  intro h
  funext j
  by_cases hj : j = i
  · subst j
    simpa [recordAt] using h
  simp [recordAt,hj]

theorem atom_limit_group {N : ι → ℕ} (hn : ∀ i, 0 < N i)
    (ht : Tendsto N P atTop) {α : ℝ} (ha : 0 < α)
    (h : ∀ i, ∃ q, α ≤ weight (N i) (H i) q) :
    FinitePrimeValues (limitMap P H) := by
  choose q hq using h
  have hg : Tendsto (fun i => (↑(2*N i : ℕ) : ℝ)) P atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => by
      show N i ≤ 2*N i
      omega) ht)
  let d : Data ι (∀ j, D ⧸ H j) :=
    ⟨P, fun i => (↑(2*N i : ℕ) : ℝ),fun i => by have := hn i; positivity,hg,recordAt H⟩
  let v := fun i => recordAt H i (q i)
  have hv : α ≤ d.atom 0 v := by
    apply ge_of_tendsto (d.converges 0 v)
    filter_upwards with i
    simpa only [Data.mass,Data.length,Real.exp_zero,one_mul,Data.indicator,Data.label,d,v,
      record_same,weight,mean] using hq i
  obtain ⟨c,hc,hu,δ,hδ,hs⟩ := d.threshold (ha.trans_le hv)
  obtain ⟨s,hcover⟩ := d.shift_cover hc hu.le
  let F := MonoidHom.pi d.η
  let J := (d.shifts c).comap F
  have hw (x : D) : ∃ w, x ∈ J → w ∈ s ∧ F x =ᶠ[(P : Filter ι)] w := by
    by_cases hx : x ∈ J
    · obtain ⟨w,hw,he⟩ := hcover (F x) hx
      exact ⟨w,fun _ => ⟨hw,he⟩⟩
    exact ⟨1,fun h => (hx h).elim⟩
  choose r hr using hw
  have he (x y : D) (hx : x ∈ J) (hy : y ∈ J) (hxy : r x = r y) :
      limitMap P H x = limitMap P H y := by
    rw [limit_same]
    have hh := (hr x hx).2
    rw [hxy] at hh
    exact (hh.trans (hr y hy).2.symm).mono fun i hi => (record_same H i _ _).mp hi
  refine ⟨J.map (limitMap P H),?_,(d.sparse_shifts hδ hs).mono ?_⟩
  · choose u hu hu' using fun x : J.map (limitMap P H) =>
      (show ∃ q ∈ J, limitMap P H q = x.val from x.property)
    let f := fun x => (⟨r (u x),(hr _ (hu x)).1⟩ : s)
    apply Finite.of_injective f
    intro x y hxy
    apply Subtype.ext
    rw [← hu' x,← hu' y]
    exact he _ _ (hu x) (hu y) (congrArg Subtype.val hxy)
  intro p hp h'
  exact hp ⟨posNat p,show F (posNat p) ∈ d.shifts c from h',rfl⟩

end Pythagorean.Principal

