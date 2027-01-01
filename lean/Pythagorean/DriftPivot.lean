import Pythagorean.DriftSlice

/-!
# A fixed periodic replacement on an arbitrary rectangle

The new modulus can be chosen after the old one. The estimate is
uniform over all other multiplicative factors and all endpoints.
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Cube Signal Finset Filter
open scoped Classical Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle} {N : ι → ℕ}
    {L : Eight → Lattice} {P : ℕ} {δ : ℝ}

theorem Regular.cyclic_pivot (h : Regular d) (hs : Structure)
    (hL : Separate L) (ho : Oblique L) (i : Eight)
    (hN : Tendsto N d.P atTop) (hd : ∀ k, d.N k = (↑(2*N k:ℕ):ℝ))
    (hP : 0 < P) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ P ∣ Q ∧ ∃ c : ZMod Q → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧
      ∀ᶠ k in (d.P : Filter ι), ∀ (A : Bool → ℤ → Prop) (χ : Eight → Phase),
        Chain P (A false) →
        ‖window L (N k) (pinned i (N k) (error (N k) (d.η k) c) χ)
          (fun b => indicator (A b))‖ < δ * scale (N k) := by
  obtain ⟨_,H,α,hH,hα,hu⟩ := hs.bounded_pivot hL ho hδ i
  have hx : (L i).1 ≠ 0 := fun he => ho i (Or.inl he)
  let Q := (L i).1.natAbs * (H*P)
  have hQ : 0 < Q := Nat.mul_pos (Int.natAbs_pos.mpr hx) (mul_pos hH hP)
  letI : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨v,hv,hb⟩ := h.prefix Q
  let c := fun x : ZMod Q => v ⟨x.val,x.val_lt⟩
  have he (a : Fin Q) : c (a.val:ZMod Q) = v a :=
    congrArg v (Fin.ext (ZMod.val_natCast_of_lt a.isLt))
  let ε := α/(8*(Q:ℝ))
  have he' : 0 < ε := by unfold ε; positivity
  refine ⟨Q,hQ,(dvd_mul_left P H).trans (dvd_mul_left _ _),c,fun x => hv _,?_⟩
  filter_upwards [hN.eventually hu,hb ε he'] with k hk hp
  intro A χ hA
  rw [hd,Nat.floor_natCast] at hp
  have ht : PrefixBound (d.η k) c (N k) (ε*(↑(2*N k:ℕ):ℝ)) := by
    intro a m hm
    rw [he]
    exact (hp a m hm).le
  obtain ⟨u,hj,hw⟩ := hk
  by_contra! hh
  obtain ⟨r,hr⟩ := hw _ _ χ (error_bound _ _ (fun _ => hv _))
    (fun _ _ => indicator_bound _ _) hh
  have hu' (j : Eight) (hne : j ≠ i) : Chain (H*P) (u r j) :=
    (narrow_chain (hj r j hne)).multiple (dvd_mul_right _ _)
  have hl := hr.trans (restricted_bound hx (mul_pos hH hP) hu'
    (hA.multiple (dvd_mul_left _ _)) _ c ht)
  have ha : (Q:ℝ)*ε = α/8 := by unfold ε; field_simp
  change α * scale (N k) ≤ (↑(2*N k+1:ℕ):ℝ) * ((Q:ℝ) * (ε*(↑(2*N k:ℕ):ℝ))) at hl
  rw [← mul_assoc (Q:ℝ),ha] at hl
  have hm : (↑(2*N k+1:ℕ):ℝ)*(↑(2*N k:ℕ):ℝ) ≤ 4 * scale (N k) := by
    unfold scale
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (N k)]
  linarith only [hl,mul_le_mul_of_nonneg_left hm hα.le,mul_pos hα (scale_pos (N k))]

end Pythagorean.Drift

