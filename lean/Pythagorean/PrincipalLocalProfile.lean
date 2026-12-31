import Pythagorean.PrincipalSplit

/-!
# From a split local model to the uniform multiplier budget

The bounded alternative includes characteristic zero. The cyclic
alternative tests dispersion of pairwise differences at a fixed depth.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Filter

variable {L : Eight → Lattice} {N k B C q : ℕ} {T : Scheme} {δ η ρ κ : ℝ}

def LocalControl (P : Trial L N T k C δ ρ) (B q : ℕ) (η : ℝ) :=
  FewRatios (fun n => T.project k (posNat n.val)) P.residual B (η/2) ∨
    ∃ (p b : ℕ) (_ : Fact p.Prime), q = p^b ∧ T ∈ models (ZMod p) ∧ Nonempty (CyclicData P p b B η)

def LocalProfiles (S : Set Scheme) : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ η ρ : ℝ, 0 < δ → 0 < η → 0 < ρ →
    ∃ B q : ℕ, ∀ α : ℝ, 0 < α → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ T ∈ S, ∀ k, δ ≤ portion L N (T.pass k) → atoms N T k α →
        ∃ P : Trial L N T k C δ ρ, LocalControl P B q η

theorem Trial.recover (P : Trial L N T k C δ ρ) (hr : ρ ≤ κ)
    (hn : 0 < N) (hd : 0 < δ) (hs : δ ≤ portion L N (T.pass k))
    (hc : ∀ (μ ν : Mass (Eight → T.LabelsAt k)), Independent ν → Near μ ν ρ →
      |μ ((T.descend k).pass k) - ν ((T.descend k).pass k)| ≤ δ/32)
    (h : LocalControl P B q η) : Nonempty (Profile L N T k (B+B*q) C δ η κ) := by
  refine ⟨P.toProfile hr ?_⟩
  rcases h with ⟨s,hb,hfew⟩|⟨p,b,hp,rfl,ht,⟨S⟩⟩
  · exact ⟨s,hb.trans (Nat.le_add_right _ _),hfew⟩
  haveI : Fact p.Prime := hp
  obtain ⟨y,hy⟩ := P.positive_column hn hd hs hc
  obtain ⟨s,hb,hfew⟩ := few_of_period (pow_pos hp.out.pos b) (S.period ht hd hy) S.few
  exact ⟨s,hb.trans (Nat.le_add_left _ _),hfew⟩

theorem local_profiles {S : Set Scheme} (h : LocalProfiles S) : Profiles S := by
  intro L hL δ η κ hd he hk
  obtain ⟨ρ,hr,hcmp⟩ := Tree.treecompare Eight (by positivity : 0 < δ/32)
  obtain ⟨B,q,hB⟩ := h L hL δ η (min ρ κ) hd he (lt_min hr hk)
  refine ⟨B+B*q,fun α ha => ?_⟩
  obtain ⟨C,hC⟩ := hB α ha
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 1,hC] with N hn hN
  intro T ht k hs hw
  obtain ⟨P,hP⟩ := hN T ht k hs hw
  exact P.recover (min_le_right _ _) hn hd hs (fun μ ν hv h' =>
    hcmp (T.descend k) μ ν hv (h'.weaken (min_le_left _ _)) k) hP

end Pythagorean.Principal

