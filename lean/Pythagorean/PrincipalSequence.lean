import Pythagorean.PrincipalStabilize
import Pythagorean.PrincipalPadding
import Pythagorean.PrincipalLocalProfile

/-!
# Reducing uniformity to sequences with finite fixed-prime data

A failure of uniformity gives an experiment at every list size. Take
the ultrafilter before extracting the common finite group. A single
list size on a large set suffices to contradict the chosen experiments.
-/

noncomputable section

namespace Pythagorean.Principal

open Filter Gaussian
open scoped Classical

variable {L : Eight → Lattice} {B : ℕ} {S : Set Scheme} {δ η κ : ℝ}

def AlongFixed (S : Set Scheme) (L : Eight → Lattice) (δ : ℝ)
    (A : ℕ → Scheme → ℕ → ℕ → Prop) :=
  ∀ (P : Ultrafilter ℕ) (N : ℕ → ℕ) (T : ℕ → Scheme) (k : ℕ → ℕ),
    (∀ i, 0 < N i) → Tendsto N P atTop → (∀ i, T i ∈ S) →
    (∀ i, δ ≤ portion L (N i) ((T i).pass (k i))) →
    ∀ (F : Type) [CommGroup F] [Finite F] (f : ∀ i, F →* (T i).LabelsAt (k i))
      (u : ℕ → F), FixedPrimes P T k f u →
      ∃ C, 0 < C ∧ ∀ᶠ i in (P : Filter ℕ), A (N i) (T i) (k i) C

theorem profile_uniform (h : AlongFixed S L δ (fun N T k C =>
    Nonempty (Profile L N T k B C δ η κ))) (α : ℝ) (ha : 0 < α) :
    ∃ C : ℕ, ∀ᶠ N in atTop, ∀ T ∈ S, ∀ k, δ ≤ portion L N (T.pass k) →
      atoms N T k α → Nonempty (Profile L N T k B C δ η κ) := by
  by_contra hf
  have hh (i : ℕ) : ∃ N ≥ i+1, ∃ T ∈ S, ∃ k, δ ≤ portion L N (T.pass k) ∧
      atoms N T k α ∧ ¬ Nonempty (Profile L N T k B i δ η κ) := by
    by_contra! hn
    refine hf ⟨i,eventually_atTop.mpr ⟨i+1,?_⟩⟩
    exact fun n hN T ht k hs hw => hn n hN T ht k hs hw
  choose N hN T ht k hs hw hbad using hh
  let P := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (P : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn (i) : 0 < N i := (Nat.succ_pos i).trans_le (hN i)
  have hl : Tendsto N P atTop :=
    (tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hN i)) tendsto_id).mono_left hp
  obtain ⟨F,a,b,f,u,hu⟩ := stabilize P hn hl ha hw
  obtain ⟨C,hC,hp'⟩ := h P N T k hn hl ht hs F f u hu
  obtain ⟨i,⟨Q⟩,hi⟩ := (hp'.and ((eventually_ge_atTop C).filter_mono hp)).exists
  exact hbad i (Q.pad hC hi)

def FixedProfiles (S : Set Scheme) : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ η ρ : ℝ, 0 < δ → 0 < η → 0 < ρ →
    ∃ B q : ℕ, AlongFixed S L δ (fun N T k C =>
      ∃ P : Trial L N T k C δ ρ, LocalControl P B q η)

theorem profiles_of_fixed (h : FixedProfiles S) : Profiles S := by
  intro L hL δ η κ hd he hk
  obtain ⟨ρ,hr,hcmp⟩ := Tree.treecompare Eight (by positivity : 0 < δ/32)
  obtain ⟨B,q,hB⟩ := h L hL δ η (min ρ κ) hd he (lt_min hr hk)
  refine ⟨B+B*q,profile_uniform ?_⟩
  intro P N T k hn hl ht hs F _ _ f u hfu
  obtain ⟨C,hC,ha⟩ := hB P N T k hn hl ht hs F f u hfu
  refine ⟨C,hC,?_⟩
  filter_upwards [ha] with i hi
  obtain ⟨Q,hQ⟩ := hi
  exact Q.recover (min_le_right _ _) (hn i) hd (hs i) (fun μ ν hv h' =>
    hcmp ((T i).descend (k i)) μ ν hv (h'.weaken (min_le_left _ _)) (k i)) hQ

end Pythagorean.Principal

