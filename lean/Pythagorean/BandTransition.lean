import Pythagorean.BandMass
import Pythagorean.BandScales

/-!
# Controlling changes of status at two distinct inputs
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset
open scoped Classical

variable {N : ℕ} {L : Eight → Lattice} {E : Finset Lattice} {i j : Eight}

theorem injective_lines {a b z w : Lattice} (h : det a b ≠ 0)
    (h₁ : dot a z = dot a w) (h₂ : dot b z = dot b w) : z = w := by
  unfold dot at h₁ h₂
  refine Prod.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)
  · unfold det
    linear_combination b.2 * h₁ - a.2 * h₂
  unfold det
  linear_combination a.1 * h₂ - b.1 * h₁

theorem line_mem {z : Lattice} (h : Inside L N z) (i : Eight) :
    (dot (L i) z).toNat ∈ segment N := by
  obtain ⟨h₁,h₂⟩ := h i
  rw [segment,mem_Icc]
  omega

theorem pair_count (hL : Separate L) (hne : i ≠ j) (hE : E ⊆ sample L N) (p q : D → Prop) :
    hits E (fun z => p (inputs L z i) ∧ q (inputs L z j)) ≤
      hits (segment N) (fun n => p (posNat n)) * hits (segment N) (fun n => q (posNat n)) := by
  rw [hits_filter,hits_filter,hits_filter,← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z => ((dot (L i) z).toNat,(dot (L j) z).toNat)) ?_ ?_
  · intro z hz
    obtain ⟨hz,hp,hq⟩ := mem_filter.mp hz
    have hu := (mem_filter.mp (hE hz)).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨line_mem hu i,hp⟩,
      mem_filter.mpr ⟨line_mem hu j,hq⟩⟩
  intro z hz w hw he
  have hu := (mem_filter.mp (hE (mem_filter.mp hz).1)).2
  have hv := (mem_filter.mp (hE (mem_filter.mp hw).1)).2
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  refine injective_lines (hL _ _ hne) ?_ ?_
  · have := (hu i).1
    have := (hv i).1
    omega
  have := (hu j).1
  have := (hv j).1
  omega

abbrev Status := ℝ → Eight → D → Prop

def Nested (T : Status) := ∀ r b : ℝ, r ≤ b → ∀ i q, T r i q → T b i q

def load (T : Status) (N : ℕ) (r : ℝ) (i : Eight) :=
  hits (segment N) (fun n => T r i (posNat n))

def volume (T : Status) (N : ℕ) (r : ℝ) :=
  ((N:ℝ)+1) * ∑ i, load T N r i

def changed (T : Status) (r b : ℝ) (i : Eight) (x : D) :=
  T b i x ∧ ¬ T r i x

theorem size_eight : Fintype.card Eight = 8 := by
  simp [Eight,Four,Fintype.card_prod]

theorem volume_bound (T : Status) (N : ℕ) (r : ℝ) :
    0 ≤ volume T N r ∧ volume T N r ≤ 16 * scale N := by
  have hu : (∑ i, load T N r i) ≤ 8 * (↑(2*N:ℕ):ℝ) := by
    refine (sum_le_sum (s := univ) (fun i _ =>
      hits_size (segment N) (fun n => T r i (posNat n)))).trans ?_
    rw [sum_const,card_univ,size_eight,nsmul_eq_mul,interval_size]
    norm_num
  refine ⟨mul_nonneg (by positivity) (sum_nonneg (fun _ _ => hits_nonneg _ _)),?_⟩
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (N:ℝ)+1)).trans ?_
  unfold scale
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

variable {T : Status} {r b δ κ : ℝ}

theorem change_bound (hT : Nested T) (hr : r ≤ b) (hδ : 0 < δ)
    (hh : δ*(volume T N b - volume T N r) ≤ δ*κ*scale N) (i : Eight) :
    hits (segment N) (fun n => changed T r b i (posNat n)) ≤ κ*((N:ℝ)+1) := by
  have h (j : Eight) :
      hits (segment N) (fun n => changed T r b j (posNat n)) =
      load T N b j - load T N r j :=
    hits_diff fun _ _ => hT r b hr j _
  rw [h]
  refine (single_le_sum (f := fun j => load T N b j - load T N r j)
    (fun j _ => (hits_nonneg _ _).trans_eq (h j)) (mem_univ i)).trans ?_
  rw [sum_sub_distrib]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < δ*((N:ℝ)+1))
  unfold volume scale at hh
  linarith only [hh]

end Pythagorean.Bands

