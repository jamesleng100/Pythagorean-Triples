import Pythagorean.Primary

/-!
# Surviving prime tuples fixed by finitely many primary operators

Successive differences preserve the exact equation on the same event.
For one more automorphism we stop just before its difference kills
the middle vector. Fixed vectors of earlier commuting operators remain fixed.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A ι : Type} [AddCommGroup A] {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A} {p : ℕ}

structure PrimeActive (F : D → AddAut A) (u : ι → Weights) (P : Ultrafilter ι)
    (p : ℕ) (x z t : A) : Prop where
  ne : z ≠ 0
  first : p • x = 0
  middle : p • z = 0
  third : p • t = 0
  active : Active F u P x z t

theorem PrimeActive.difference (h : PrimeActive F u P p x z t)
    (f : AddAut A) (hf : ∀ q, Commute f (F q)) (hn : f z ≠ z) :
    PrimeActive F u P p (f x - x) (f z - z) (f t - t) := by
  have hz (v : A) (hv : p • v = 0) : p • (f v - v) = 0 := by
    rw [smul_sub,← map_nsmul,hv,map_zero,sub_zero]
  refine ⟨sub_ne_zero.mpr hn,hz _ h.first,hz _ h.middle,hz _ h.third,?_⟩
  apply h.active.map (f.toAddMonoidHom - AddMonoidHom.id A)
  intro q v
  change (f * F q) v - F q v = F q (f v - v)
  rw [map_sub,(hf q).eq]
  rfl

theorem PrimeActive.fix_one (h : PrimeActive F u P p x z t)
    (f : AddAut A) (hf : ∀ q, Commute f (F q)) (B : Finset (AddAut A))
    (hc : ∀ g ∈ B, Commute g f) (hb : ∀ g ∈ B, g z = z)
    (n : ℕ) (hn : (fun a => f a - a)^[n] z = 0) :
    ∃ a b c, PrimeActive F u P p a b c ∧ f b = b ∧ ∀ g ∈ B, g b = b := by
  induction n generalizing x z t with
  | zero => exact (h.ne hn).elim
  | succ n ih =>
    by_cases he : f z = z
    · exact ⟨x,z,t,h,he,hb⟩
    rw [Function.iterate_succ_apply] at hn
    have hb' (g) (hg : g ∈ B) : g (f z - z) = f z - z := by
      rw [map_sub]
      change (g*f) z - g z = _
      rw [(hc _ hg).eq]
      change f (g z) - g z = _
      rw [hb _ hg]
    exact ih (h.difference f hf he) hb' hn

theorem PrimeActive.fix_finite (h : PrimeActive F u P p x z t) (hp : p.Prime)
    (B : Finset (AddAut A)) (hf : ∀ f ∈ B, ∀ q, Commute f (F q))
    (hc : ∀ f ∈ B, ∀ g ∈ B, Commute g f)
    (he : ∀ f ∈ B, ∃ n : ℕ, f ^ (p^n) = 1) :
    ∃ a b c, PrimeActive F u P p a b c ∧ ∀ g ∈ B, g b = b := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨x,z,t,h,by simp⟩
  | @insert f B _ ih =>
    have h₀ : f ∈ insert f B := Finset.mem_insert_self _ _
    have hB (g) (hg : g ∈ B) : g ∈ insert f B := Finset.mem_insert_of_mem hg
    obtain ⟨a,b,c,h',hb⟩ := ih (fun g hg => hf g (hB _ hg))
      (fun g hg j hj => hc g (hB _ hg) j (hB _ hj)) (fun g hg => he g (hB _ hg))
    obtain ⟨n,hn⟩ := he _ h₀
    obtain ⟨a',b',c',h'',h₁,h₂⟩ := h'.fix_one f (hf _ h₀) B
      (fun g hg => hc _ h₀ g (hB _ hg)) hb (p^n)
      (difference_nilpotent hp f hn h'.middle h'.ne)
    refine ⟨a',b',c',h'',?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact h₁
    · exact h₂ _ hg

end Pythagorean.Labels
