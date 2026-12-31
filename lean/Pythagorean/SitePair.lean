import Pythagorean.FreezeSite
import Pythagorean.SamplePair

/-!
# A sample with prescribed shifts supplies all the algebraic data
-/

noncomputable section

namespace Pythagorean.Faces.Site

open Set Filter PrimeScale

variable {d s r C : ℕ} {K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {E : Set (Probe d s)} {D e : ℤ}
    {Q : Ultrafilter (Sample (Site d s r))}

def Rich (Q : Ultrafilter (Sample (Site d s r))) (E : Set (Probe d s)) (D e : ℤ) :=
  ∀ v u i j, ∀ᶠ x in (Q : Filter (Sample (Site d s r))), testPoint (fixed e) (shifts D v) (shifts D u) i j x ∈ E

theorem make_sampling (hd : 0 < d) (hw : ProbeFamily w E)
    (hq : (Q : Filter (Sample (Site d s r))) ≤ typical (Site d s r) C) (hD : D ≠ 0) (he : e ≠ 0) (h : Rich Q E D e) :
    Sampling w E Q changes (fixed e) (shifts D) where
  clean := clean e
  split := split D
  ready := by
    intro v hv
    refine ⟨clean e,split D v,?_,freeze_output η hq hD he hv⟩
    intro j
    filter_upwards [h v 0 ⟨0,hd⟩ j] with x hx
    have hm := hw.main _ hx
    simpa only [Probe.main,testPoint,shifts,travel,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero,mul_zero,add_zero,shifted] using hm
  grid := fun _ ht => freeze_grid w hq hD he ht
  test := h
  off := off D
  add := add D

def richPair (d s r p m : ℕ) (E : Set (Probe d s)) :=
  ∃ (l n C : ℕ) (Q : Ultrafilter (Sample (Site d s r))),
    0 < l ∧ l < n ∧ ¬ p ∣ n ∧ l ≡ n [MOD p^m] ∧ (Q : Filter (Sample (Site d s r))) ≤ typical (Site d s r) C ∧
    Rich Q E ((l:ℤ)*n) l ∧ Rich Q E ((l:ℤ)*n) n

theorem make_pair (hd : 0 < d) (hw : ProbeFamily w E) {p m : ℕ}
    (h : richPair d s w.topList.ncard p m E) :
    Nonempty (SamplePair w E (changes (s := s) (r := w.topList.ncard)) p m) := by
  obtain ⟨l,n,C,Q,hl,hn,hu,hc,hq,h₁,h₂⟩ := h
  have hl' : (l : ℤ) ≠ 0 := by omega
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hD := mul_ne_zero hl' hn'
  refine ⟨⟨Q,l,n,hl,hn,hu,hc,fixed l,fixed n,shifts ((l:ℤ)*n),
    make_sampling hd hw hq hD hl' h₁, make_sampling hd hw hq hD hn' h₂,
    fun x => ⟨rfl,rfl⟩,?_⟩⟩
  intro v j x
  rw [scale_argument,scale_argument]
  ring

theorem field_of_rich (p : ℕ) [Fact p.Prime]
    (h : ∀ (K : Type) [Field K] [Algebra (ZMod p) K] [IsAlgClosed K] (η : Pythagorean.D →* Kˣ),
      Diffuse η → ∀ d : ℕ, 0 < d → ∀ w : Presentation (Variables d) K η, Least w →
      ∃ (s : ℕ) (E : Set (Probe d s)), ProbeFamily w E ∧
        ∀ m, richPair d s w.topList.ncard p m E) :
    FieldInput p := by
  apply field_of_samples
  intro K _ _ _ η hd d hd' w hw
  obtain ⟨s,E,he,hh⟩ := h K η hd d hd' w hw
  exact ⟨s,E,he,_,_,fun m => make_pair hd' he (hh m)⟩

end Pythagorean.Faces.Site

