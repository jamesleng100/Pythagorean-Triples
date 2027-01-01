import Pythagorean.FrameVisits

/-!
# A measurable change of frames keeps the pullback inside the generated subgroup
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)



variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

open Pattern

variable (p : Pins b) (a : p.Approximation)

def Adjusted := ∀ᵐ x ∂A.μ, ∃ u ∈ Set.range a.e, p.AtTime (d.v x) u (3*p.ε)

theorem adjust (h : d.Based) : ∃ e : k.Book ψ b, e.Adjusted p a := by
  obtain ⟨q,n,hn,he⟩ := timing (d.visit_meas p) (d.visit_pos p h)
  let j (t : D) := (a.g t⁻¹).val
  let F (t : D) (i : I) (x : A.X) :=
    k.advance t⁻¹ (A.T.T t x) (d.f (A.T.T t x) ((j t).val i))
  have hm (t : D) (i : I) : Measurable[A.U,inferInstance] (F t i) := by
    have ht : Measurable[A.U,A.U] (A.T.T t) := A.closed.2.1 t
    letI : MeasurableSpace A.X := A.U
    exact k.advance_meas t⁻¹ ht ((d.meas _).comp ht)
  let f (x : A.X) (i : I) := F (q (n x)) i x
  have hf (i : I) : Measurable[A.U,inferInstance] (fun x => f x i) := by
    letI : MeasurableSpace A.X := A.U
    exact choose_time (f := fun m => F (q m) i) (fun m => hm (q m) i) hn
  have hg : ∀ᵐ x ∂A.μ, k.Chart ψ b x (f x) ∧
      ∃ u ∈ Set.range a.e, p.AtTime (k.values ψ x (f x)) u (3*p.ε) := by
    filter_upwards [he,d.good,d.good_times] with x hx hx' hy
    let t := q (n x)
    have ht := hy t
    have hb := ht.1.reindex (j t)
    have hi : A.T.T t⁻¹ (A.T.T t x) = x := by rw [← A.T.mul,inv_mul_cancel,A.T.one]
    constructor
    · have hr := hb.advance (ht.2.2 t⁻¹) (by rw [inv_inv,hi]; exact hx'.2.2 t) ht.2.1
      rw [hi] at hr
      exact hr
    refine ⟨a.e t⁻¹,Set.mem_range_self _,?_⟩
    have hv : k.values ψ x (f x) =
        fun i => b.U t⁻¹ (d.v (A.T.T t x) ((j t).val i)) := by
      funext i
      have heq := ht.2.1 t⁻¹ _ (hb.into i)
      rw [hi] at heq
      exact heq
    rw [hv]
    have hu : p.AtTime (d.v (A.T.T t x)) 1 p.ε := hx
    exact hu.adjust ht.1.distances (a.near t⁻¹)
  exact ⟨{d with f := f,meas := hf,charts := hg.mono fun _ h => h.1},hg.mono fun _ h => h.2⟩

variable {d p a}

theorem adjusted_edge (ha : d.Adjusted p a) (q : D) :
    ∀ᵐ x ∂A.μ, ∃ g : p.L, (∀ i, k.advance q x (d.f x (g.val.val i)) = d.f (A.T.T q x) i) ∧
      ∃ u ∈ Set.range a.e, ∃ v ∈ Set.range a.e, p.Close g.val (q⁻¹ * v * u⁻¹) (6*p.ε) := by
  filter_upwards [d.good,d.good_times,ha,(A.T.preserves q).quasiMeasurePreserving.ae ha]
    with x hx ht hu hv
  obtain ⟨g,hg,hg'⟩ := d.edge hx (ht q)
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨v,hv,hv'⟩ := hv
  have he := hu'.edge hv' hx.1.distances hg'
  rw [show 3*p.ε + 3*p.ε = 6*p.ε by ring] at he
  exact ⟨⟨g,he.mem le_rfl⟩,hg,u,hu,v,hv,he⟩

end Book

end Kind
end Pythagorean.Codes

