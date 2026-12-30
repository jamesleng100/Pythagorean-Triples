import Pythagorean.CentralChoice

/-!
# A single designated lift for the surviving relation
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ δ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A} {l : D → H}

def exactEvent (R : H →* AddAut A) (l : D → H) (x z t : A) : Set Param :=
  {p | R (l (legOne p)) x + R (l (legTwo p)) z + t = 0}

theorem core_translate {d : H} (hd : d ∈ coreStab (kernelCore σ R t))
    (hx : kernelCore σ R x = kernelCore σ R t) :
    kernelCore σ R (R d x) = kernelCore σ R t := by
  have hh : conjugate d (kernelCore σ R x) = kernelCore σ R t := by rw [hx]; exact hd
  rwa [kernelCore,core_transport,fixed_transport] at hh

structure CentralRelation (σ : H →* Λ) (R : H →* AddAut A) (l : D → H)
    (u : ι → Weights) (P : Ultrafilter ι) (x z t : A) : Prop where
  central : ∀ q, l q ∈ centralLifts σ R t
  escape : Escape σ (fun q => σ (l q)) R u P
  first : kernelCore σ R x = kernelCore σ R t
  second : kernelCore σ R z = kernelCore σ R t
  survives : ¬ Rare u P (exactEvent R l x z t)

theorem CommonCore.designate (hc : CommonCore σ δ R x z t)
    (hs : Surviving σ δ R u P {1} x z t) (he : Escape σ δ R u P) (hk : SmallKernel σ R) :
    ∃ (l : D → H) (a b : H), FiniteChange δ (fun q => σ (l q)) ∧
      CentralRelation σ R l u P (R a x) (R b z) t := by
  classical
  obtain ⟨l,B,hl,hB⟩ := hc.fixed.choose he.onto hk
  obtain ⟨C,hC⟩ := hB.represent hk
  let K := coreStab (kernelCore σ R t)
  let E := fun a b => {p | a ∈ K ∧ b ∈ K ∧ p ∈ exactEvent R l (R a x) (R b z) t}
  have hm : ∃ a b, ¬ Rare u P (E a b) := by
    by_contra! hn
    have hr : Rare u P (⋃ a ∈ C, ⋃ b ∈ C, E a b) :=
      Rare.finiteUnion fun a _ => Rare.finiteUnion fun b _ => hn a b
    apply hs
    apply hr.mono
    rintro p ⟨g,j,hg,hj,heq⟩
    obtain ⟨a,ha,ha',ea⟩ := hC _ _ (Near.singleton.mp hg)
    obtain ⟨b,hb,hb',eb⟩ := hC _ _ (Near.singleton.mp hj)
    rw [ea _ hc.first,eb _ hc.second] at heq
    exact mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨b,hb,ha',hb',heq⟩⟩
  obtain ⟨a,b,hn⟩ := hm
  have hne : (E a b).Nonempty := by
    by_contra h
    exact hn ((Rare.empty u P).mono fun p hp => (h ⟨p,hp⟩).elim)
  obtain ⟨_,ha,hb,_⟩ := hne
  exact ⟨l,a,b,hB.change,hl,he.change hB.change,core_translate ha hc.first,
    core_translate hb hc.second,fun hr => hn (hr.mono fun _ hp => hp.2.2)⟩

theorem Surviving.central [Countable Λ] (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) (ha : AtomProblem u P) :
    ∃ (l : D → H) (a b : H), FiniteChange γ (fun q => σ (l q)) ∧
      CentralRelation σ R l u P (R a x) (R b z) t := by
  obtain ⟨δ,a,b,hδ,he',hs',hc⟩ := hs.common_core he hk ha
  obtain ⟨l,c,d,hf,h⟩ := hc.designate hs' he' hk
  refine ⟨l,c*a,d*b,hδ.trans hf,?_⟩
  rw [map_mul,map_mul]
  exact h

end Pythagorean.Labels
