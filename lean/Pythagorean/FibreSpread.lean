import Pythagorean.ArithRelation

/-!
# Conditional uniformity forces a large slice of a positive event

The positive fraction is chosen before the finite quotient. It can
therefore be used in the dimension comparison on any finite subgroup.
-/

noncomputable section

namespace Pythagorean.Recovery

open Filter Set
open scoped Topology

variable {ι C : Type} {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}

theorem not_rare_lower (h : ¬ Rare u P E) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ (∀ᶠ i in (P : Filter ι),
      (u i).mean (E.indicator fun _ => (1:ℝ)) < ε) := by
  by_contra! hn
  apply h
  rw [Rare,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hn ε he] with i hi
  have h₀ : 0 ≤ (u i).mean (E.indicator fun _ => (1:ℝ)) :=
    (u i).mean_nonneg fun p => by by_cases hp : p ∈ E <;> simp [hp]
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg h₀]

variable [Fintype C]

def uniformOnFibres (u : ι → Weights) (P : Ultrafilter ι) (a b : Param → C) : Prop :=
  ∀ f : C → C → ℝ, Tendsto (fun i => (u i).mean fun p =>
    f (a p) (b p) - (∑ x, f x (b p)) / Fintype.card C) (P : Filter ι) (𝓝 0)

def UniformQuotients (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {G : Type} [CommGroup G] [Fintype G] (ξ : D →* G), Function.Surjective ξ →
    uniformOnFibres u P (fun p => ξ (legOne p)) (fun p => ξ (legTwo p))

def LargeSlice (a b : Param → C) (E : Set Param) (ε : ℝ) : Prop :=
  ∃ (y : C) (X : Finset C), ε * Fintype.card C ≤ X.card ∧
    ∀ x ∈ X, ∃ p ∈ E, a p = x ∧ b p = y

theorem uniformOnFibres.large [Nonempty C] {a b : Param → C} (h : uniformOnFibres u P a b)
    {ε : ℝ} (hε : 0 < ε)
    (he : ¬ (∀ᶠ i in (P : Filter ι), (u i).mean (E.indicator fun _ => (1:ℝ)) < ε)) :
    LargeSlice a b E (ε/2) := by
  classical
  let X := fun y => Finset.univ.filter fun x => ∃ p ∈ E, a p = x ∧ b p = y
  let f := fun x y => if x ∈ X y then (1:ℝ) else 0
  have hmem (x y) : x ∈ X y ↔ ∃ p ∈ E, a p = x ∧ b p = y := by simp [X]
  by_contra hn
  have hcard (y) : ((X y).card:ℝ) < ε/2 * Fintype.card C :=
    lt_of_not_ge fun h₀ => hn ⟨y,X y,h₀,fun x hx => (hmem x y).mp hx⟩
  have hprob (y) : (∑ x, f x y) / Fintype.card C < ε/2 := by
    apply (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card C : ℝ))).mpr
    simpa [f] using hcard y
  have hbound (p) : E.indicator (fun _ => (1:ℝ)) p ≤
      f (a p) (b p) - (∑ x, f x (b p)) / Fintype.card C + ε/2 := by
    have h₁ : E.indicator (fun _ => (1:ℝ)) p ≤ f (a p) (b p) := by
      by_cases hp : p ∈ E
      · have hm := (hmem (a p) (b p)).mpr ⟨p,hp,rfl,rfl⟩
        simp [hp,f,hm]
      · rw [indicator_of_notMem hp]
        unfold f
        split <;> norm_num
    linarith [hprob (b p)]
  apply he
  filter_upwards [(h f).eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with i hi
  refine ((u i).mean_mono hbound).trans_lt ?_
  rw [Weights.mean_add,Weights.mean_const]
  linarith

theorem UniformQuotients.slices (h : UniformQuotients u P) (he : ¬ Rare u P E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {G : Type} [CommGroup G] [Fintype G] (ξ : D →* G),
      Function.Surjective ξ → LargeSlice (fun p => ξ (legOne p)) (fun p => ξ (legTwo p)) E ε := by
  obtain ⟨ε,hε,hh⟩ := not_rare_lower he
  exact ⟨ε/2,by positivity,fun ξ hξ => (h ξ hξ).large hε hh⟩

end Pythagorean.Recovery
