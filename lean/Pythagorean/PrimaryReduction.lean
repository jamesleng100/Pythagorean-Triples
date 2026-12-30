import Pythagorean.PrimeActive
import Pythagorean.CentralDifference

/-!
# Removing the primary part of a finite central kernel image
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l : D → H} {u : ι → Weights} {P : Ultrafilter ι}
  {x z t : A} {p : ℕ}

def FixedPrimary (σ : H →* Λ) (R : H →* AddAut A) (p : ℕ) (z : A) : Prop :=
  ∀ k, σ k = 1 → ∀ e : ℕ, R k ^ (p^e) = 1 → R k z = z

theorem CentralKernel.primary (hk : CentralKernel σ R) (p : ℕ) :
    ∃ B : Finset (AddAut A), ∀ f, f ∈ B ↔
      (∃ k, σ k = 1 ∧ R k = f) ∧ ∃ n : ℕ, f ^ (p^n) = 1 := by
  classical
  obtain ⟨C,hC⟩ := hk.finite
  let S := fun f : AddAut A => (∃ k, σ k = 1 ∧ R k = f) ∧ ∃ n : ℕ, f ^ (p^n) = 1
  refine ⟨C.filter S,fun f => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨k,he,rfl⟩ := h.1
  exact hC k he

theorem CentralSystem.fix_primary (hc : CentralSystem σ R l u P)
    (hp : p.Prime) (h : PrimeActive (fun q => R (l q)) u P p x z t) :
    ∃ a b c, PrimeActive (fun q => R (l q)) u P p a b c ∧ FixedPrimary σ R p b := by
  obtain ⟨B,hB⟩ := hc.kernel.primary p
  have hf (f) (h : f ∈ B) (q) : Commute f (R (l q)) := by
    obtain ⟨k,he,rfl⟩ := ((hB _).mp h).1
    exact (hc.kernel.commutes _ _ he).symm
  have hh (f) (h : f ∈ B) (g) (hg : g ∈ B) : Commute g f := by
    obtain ⟨k,he,rfl⟩ := ((hB _).mp h).1
    obtain ⟨j,_,rfl⟩ := ((hB _).mp hg).1
    exact hc.kernel.commutes _ _ he
  obtain ⟨a,b,c,h',hb⟩ := h.fix_finite hp B hf hh (fun f h => ((hB _).mp h).2)
  exact ⟨a,b,c,h',fun k hk n hn => hb _ ((hB _).mpr ⟨⟨k,hk,rfl⟩,n,hn⟩)⟩

theorem CentralSystem.fixed_all (hc : CentralSystem σ R l u P)
    (h : PrimeActive (fun q => R (l q)) u P p x z t) (hf : FixedPrimary σ R p z) :
    FixedPrimary σ R p x ∧ FixedPrimary σ R p t := by
  have hh (k : H) (hk : σ k = 1) (n : ℕ) (hn : R k ^ (p^n) = 1) :
      R k x = x ∧ R k t = t := by
    have ha := hc.difference_active h.active hk
    rcases ha.dichotomy hc.escape with he | he
    · exact ⟨sub_eq_zero.mp he.1,sub_eq_zero.mp he.2.2⟩
    · exact (he.2.1 (sub_eq_zero.mpr (hf k hk n hn))).elim
  exact ⟨fun k hk n hn => (hh k hk n hn).1,fun k hk n hn => (hh k hk n hn).2⟩

end Pythagorean.Labels
