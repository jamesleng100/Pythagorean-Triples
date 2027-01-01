import Pythagorean.CodeOccurs
import Pythagorean.CodeCompatible

/-!
# The atoms exhaust the conditional lists

Round a line to a ball of radius one half. Almost surely every ball
that is hit has positive hitting probability. At an independent hit
of this ball, separation forces the very same normalized name.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

namespace Catalogue

variable (F : Catalogue A P)


theorem common_valid :
    ∀ᵐ x ∂A.μ, ∀ c, F.common x c → Valid (state A x) c := by
  filter_upwards [ae_all_iff.mpr (same_state A P)] with x hx c hc
  obtain ⟨a,ha⟩ := hc
  obtain ⟨y,hy,he⟩ := meet_positive ha (hx a.i)
  rw [← he]
  exact (F.sound hy).1

theorem common_separated (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ x ∂A.μ, ∀ c e, F.common x c → F.common x e → Separated (A := A) (state A x) c e := by
  have h := ae_all_iff.mpr (fun d => ae_all_iff.mpr (F.pair_compatible hs hp hc d))
  filter_upwards [h,ae_all_iff.mpr (same_state A P)] with x hx hu c e h₁ h₂
  obtain ⟨d,hd⟩ := h₁
  obtain ⟨a,ha⟩ := h₂
  obtain ⟨y,hy,hz,he⟩ := meet_positive hd ((hx d a).and (hu d.i))
  obtain ⟨z,hz₁,hz₂⟩ := meet_positive ha hz
  rw [← he]
  exact hz₂ c e hy hz₁

theorem hits {x : A.X} {a : Components.Order}
    (he : ∀ᵐ y ∂drawLaw A P a.i x, states A y a.i = state A x)
    (hr : ∀ᵐ y ∂drawLaw A P a.i x, ∀ᵐ z ∂drawLaw A P a.i x, F.Compatible a a y z) :
    ∀ᵐ y ∂drawLaw A P a.i x, ∀ c, F.available a y c → F.occurs a x c := by
  let B (j : ℕ) (z : Three A.X) := ∃ e, F.available a z e ∧ Near (state A x) j e
  have ht := ae_all_iff.mpr (fun j => positive_at_draw (drawLaw A P a.i x) (B j))
  filter_upwards [he,hr,ht] with y hy hz hb c hc
  obtain ⟨j,hj⟩ := ball_exists (state A x) c
  have hv := (F.sound hc).1
  rw [hy] at hv
  intro hn
  apply hb j ⟨c,hc,hj⟩
  filter_upwards [he,hz,hn] with z hz' h hn'
  rintro ⟨e,he',hj'⟩
  have hv' := (F.sound he').1
  have hce := h c e hc he'
  rw [hy] at hce
  rw [hz'] at hv'
  exact hn' ((hce.ball hv hv' hj hj').symm ▸ he')

theorem occurrence_test_meas (a : Components.Order) :
    MeasurableSet {y | ∀ c, F.available a y c → F.occurs a (a.i.view y) c} := by
  have h (y : Three A.X) : (∀ c, F.available a y c → F.occurs a (a.i.view y) c) ↔
      ∀ n, Legal (fibre A P y) (states A y) a (F.read a n y) →
        F.occurs a (a.i.view y) (F.read a n y).1 := by
    constructor
    · exact fun h n hn => h _ ⟨n,hn,rfl⟩
    rintro h _ ⟨n,hn,rfl⟩
    exact h n hn
  simp only [h]
  exact all_meas fun n => imp_meas (F.legal_meas a n)
    (F.occurs_meas a (view_meas a.i) (F.measurable a n).fst)

theorem available_occurs (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (a : Components.Order) :
    ∀ᵐ y ∂(A.triple P).law, ∀ c, F.available a y c → F.occurs a (a.i.view y) c := by
  refine reassemble A.closed.1 (a.i.marginal (A.triple P)) (F.occurrence_test_meas a) ?_
  filter_upwards [same_state A P a.i,F.pair_compatible hs hp hc a a,same_draws A P a.i] with x he hr hd
  filter_upwards [F.hits (a := a) he hr,hd] with y hy hz c hc'
  unfold occurs
  rw [hz]
  exact hy c hc'

end Catalogue
end Pythagorean.Codes

