import Pythagorean.PrincipalProfile

/-!
# Selecting a fixed tuple of labels on the actual solutions
-/

noncomputable section

namespace Pythagorean.Principal.Profile

open Set Gaussian
open scoped Classical

variable {L : Eight → Lattice} {N k B C : ℕ} {T : Scheme} {δ η κ : ℝ}
    (P : Profile L N T k B C δ η κ) {E : Set (Eight → D)}

def useful (r : Fin C) (x : Eight → D) :=
  allHeavy (P.law r) η ((T.descend k).prefixAt k) (T.labels k x)

theorem heavy_mass (hd : 0 < δ) (hs : E ⊆ T.pass k) (hp : δ ≤ portion L N E)
    (hl : ∀ r, P.joint r ((T.descend k).lightSuccess (P.law r) η k) ≤ δ/16) :
    δ/2 ≤ actual L N (⋃ r ∈ Finset.univ, {x | x ∈ E ∧ P.useful r x}) := by
  let A := {y | y ∈ (T.descend k).pass k ∧
    ∀ r, ¬ allHeavy (P.law r) η ((T.descend k).prefixAt k) y}
  let W := ⋃ r ∈ Finset.univ, {x | x ∈ E ∧ P.useful r x}
  have ha : portion L N (T.labels k ⁻¹' A) ≤ 4*(δ/16)+δ/4 :=
    P.combine A _ (by positivity) (fun r =>
      ((P.joint r).mono (B := (T.descend k).lightSuccess (P.law r) η k)
        fun _ hy => ⟨hy.1,hy.2 r⟩).trans (hl r))
  have he : E \ W ⊆ T.labels k ⁻¹' A := by
    rintro x ⟨hx,hx'⟩
    exact ⟨(T.descend_pass k x).mpr (hs hx),fun r hu =>
      hx' (mem_iUnion₂.mpr ⟨r,Finset.mem_univ _,hx,hu⟩)⟩
  have hw : actual L N (E ∩ W) ≤ actual L N W := (actual L N).mono inter_subset_right
  have hb : actual L N (E \ W) ≤ 4*(δ/16)+δ/4 := (portion_mono _ _ he).trans ha
  change δ ≤ actual L N E at hp
  change δ/2 ≤ actual L N W
  linarith only [hp,hw,hb,(actual L N).split E W]

def threshold (δ η : ℝ) (C : ℕ) :=
  (δ/2/(C+1))/((↑((budget η)^Fintype.card Eight) : ℝ)+1)

theorem select_part (hn : 0 < N) (hd : 0 < δ) (he : 0 < η)
    (hm : δ/2 ≤ actual L N (⋃ r ∈ Finset.univ, {x | x ∈ E ∧ P.useful r x})) :
    atoms N T k ((η/2)/(B+1)) ∧ fixedPart L N T k E (threshold δ η C) := by
  let μ := actual L N
  obtain ⟨r,_,hr⟩ := μ.select (half_pos hd)
    (by simp : (Finset.univ : Finset (Fin C)).card ≤ C) (fun r => {x | x ∈ E ∧ P.useful r x}) hm
  have hδ : 0 < δ/2/(C+1) := by positivity
  have hex : {x | x ∈ E ∧ P.useful r x}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,μ.empty] at hr
    exact hδ.not_ge hr
  obtain ⟨x,_,hx⟩ := hex
  refine ⟨P.heavy_implies_atoms hn he r _ hx,?_⟩
  obtain ⟨s,hs,hcover⟩ := heavy_boxes (P.law_independent hn r).total he
    ((T.descend k).prefixAt k)
  let A := fun u => {x | x ∈ E ∧ (T.descend k).agrees k (T.labels k x) u}
  have ha : {x | x ∈ E ∧ P.useful r x} ⊆ ⋃ u ∈ s, A u := by
    rintro y ⟨hy,hy'⟩
    obtain ⟨u,hu,h⟩ := (hcover _).mp hy'
    exact mem_iUnion₂.mpr ⟨u,hu,hy,h⟩
  obtain ⟨u,_,hu⟩ := μ.select hδ hs A (hr.trans (μ.mono ha))
  obtain ⟨v,rfl⟩ := T.represents k u
  exact ⟨v,hu.trans (μ.mono fun y hy => ⟨hy.1,(T.descend_agrees k y v).mp hy.2⟩)⟩

end Pythagorean.Principal.Profile

