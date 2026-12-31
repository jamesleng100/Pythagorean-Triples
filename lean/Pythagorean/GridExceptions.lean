import Pythagorean.LocalClasses
import Pythagorean.PowerSamples

/-!
# Only finitely many exceptional slopes occur on one fixed outer box
-/

noncomputable section

namespace Pythagorean.Local

open Set Commuting Labels

variable {f : D → ℂˣ} {γ a b c : ℂ} {E : Set Param} {d : ℕ} {δ : ℝ} {B : Set ℂˣ}

theorem finite_bad_grid (h : Row f E a b c) (hc : c ≠ 0) (hf : FiniteDefect f)
    (hδ : 0 < δ) (hh : (correction f γ '' cell d δ).Finite) (hb : B.Finite)
    (g : Grid) (hg : 1 ≤ g.B) {C : Set (Classes d)} (hC : C.Finite)
    (ht : ∀ {N} (x : Grid.Square N), coset d (legOne (g.shape x)) ∈ C) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ {N} (x : Grid.Square N),
      g.shape x ∈ bad f a c γ E → correction f γ (legTwo (g.shape x)) ∈ B →
      (g.shape x).third ≤ 2*(g.shape x).second → level (g.shape x) ∈ S := by
  have ha := finite_on_slice (error_defect hf γ) hh hδ hC (Real.log g.size)
  have hm : 0 < g.size := by unfold Grid.size; omega
  obtain ⟨hk,hs⟩ := first_compact (show 0 < (1/(g.size:ℝ))^2 by positivity)
  let K := interval ((1/(g.size:ℝ))^2)
  let Z := fun j r : ℂˣ => exceptionalZeros K (a*j) (b*r) c (γ/2)
  have hu (j) : (⋃ r ∈ B, Z j r).Finite := hb.biUnion (fun r _ => finite_zeros hk hs _ _ _ hc)
  refine ⟨_,ha.biUnion (fun j _ => hu j),?_⟩
  intro N x hx hy hz
  have hh' := upper_size hg x
  have hm' : level (g.shape x) ∈ K := ⟨_,level_bounds hm hh' hz,(squared_level _).symm⟩
  refine mem_iUnion₂.mpr ⟨_,⟨legOne (g.shape x),⟨ht x,arch_bounds hm hh'⟩,rfl⟩,?_⟩
  exact mem_iUnion₂.mpr ⟨_,hy,bad_test h hx hm'⟩

open Sieve

theorem finite_bad_box (h : Row f E a b c) (hc : c ≠ 0) (hf : FiniteDefect f)
    (hd : 0 < d) (hδ : 0 < δ) (hh : (correction f γ '' cell d δ).Finite) (hb : B.Finite)
    (l r k y : ℕ) (hr : d ≤ r) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ n p, p ∈ (weights (l,r,k,y,n)).shapes →
      p ∈ bad f a c γ E → correction f γ (legTwo p) ∈ B →
      p.third ≤ 2*p.second → level p ∈ S := by
  classical
  let s := levels r k y
  let g := fun i : Angle l × s.Draw => s.grid i.2 (offset l i.1) (l+1) (ordered l i.1)
  have hy : d ≤ s.Y := by change d ≤ r+9+k+y; omega
  have hs (i : Angle l × s.Draw) : ∃ S : Set ℂ, S.Finite ∧ ∀ {N} (x : Grid.Square N),
      (g i).shape x ∈ bad f a c γ E → correction f γ (legTwo ((g i).shape x)) ∈ B →
      ((g i).shape x).third ≤ 2*((g i).shape x).second → level ((g i).shape x) ∈ S := by
    obtain ⟨C,hC,ht⟩ := grid_classes hd s hy i.2 (ordered l i.1)
    exact finite_bad_grid h hc hf hδ hh hb (g i) (Nat.succ_pos l) hC ht
  choose S hs he using hs
  refine ⟨_,finite_iUnion hs,?_⟩
  intro n p hp
  obtain ⟨⟨j,x⟩,_,rfl⟩ := Finset.mem_image.mp hp
  exact fun hh' hw hu => mem_iUnion.mpr ⟨j,he j x hh' hw hu⟩

end Pythagorean.Local

