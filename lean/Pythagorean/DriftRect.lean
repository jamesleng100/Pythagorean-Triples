import Pythagorean.LocalMass

/-!
# Equidistribution in a rectangle cut out of the sampled polygon
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Residues Finset Cube Filter
open scoped Topology Classical

structure Rect where
  lo : Lattice
  hi : Lattice

namespace Rect

def contains (R : Rect) (z : Lattice) :=
  z.1 ∈ Icc R.lo.1 R.hi.1 ∧ z.2 ∈ Icc R.lo.2 R.hi.2

def whole (N : ℕ) : Rect := ⟨(-(N:ℤ),-(N:ℤ)),(N,N)⟩

def cut (R : Rect) (L : Eight → Lattice) (N : ℕ) :=
  (sample L N).filter R.contains

def part (R : Rect) (L : Eight → Lattice) (N : ℕ) {Q : ℕ} (r : Plane Q) :=
  (R.cut L N).filter fun z => reduce Q z = r

def count (R : Rect) (L : Eight → Lattice) (N : ℕ) {Q : ℕ} (r : Plane Q) :=
  ((R.part L N r).card:ℝ) / scale N

theorem full (L : Eight → Lattice) (N : ℕ) : (whole N).cut L N = sample L N :=
  filter_true_of_mem fun _ hz => mem_product.mp (mem_filter.mp hz).1

def sidesLost (R : Rect) (N : ℕ) (v : Lattice) :=
  fibres N (1,0) (boundary R.lo.1 R.hi.1 v.1) ∪
    fibres N (0,1) (boundary R.lo.2 R.hi.2 v.2)

def extra (v : Lattice) := 2*(v.1.natAbs+1)+2*(v.2.natAbs+1)

theorem extra_bound (R : Rect) (N : ℕ) (v : Lattice) :
    (R.sidesLost N v).card ≤ extra v * (2*N+1) := by
  rw [sidesLost,extra,add_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (fibre_bound (a := (1,0)) (by simp [Prod.ext_iff]) N _).trans
      (Nat.mul_le_mul_right _ (boundary_bound _ _ _))
  exact (fibre_bound (a := (0,1)) (by simp [Prod.ext_iff]) N _).trans
    (Nat.mul_le_mul_right _ (boundary_bound _ _ _))

theorem extra_mem {R : Rect} {v z : Lattice} {N : ℕ} (hz : z ∈ Gaussian.box N)
    (hc : R.contains z) (h : ¬ R.contains (z+v)) : z ∈ R.sidesLost N v := by
  by_cases h₁ : z.1+v.1 ∈ Icc R.lo.1 R.hi.1
  · have h₂ : z.2+v.2 ∉ Icc R.lo.2 R.hi.2 := fun hh => h ⟨h₁,hh⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hz,by simpa [dot] using boundary_mem hc.2 h₂⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hz,by simpa [dot] using boundary_mem hc.1 h₁⟩)

variable {L : Eight → Lattice} {Q : ℕ}

theorem compare (R : Rect) (hL : Separate L) (r s : Plane Q) (N : ℕ) :
    (R.part L N r).card ≤ (R.part L N s).card +
      (cost L (back (s-r)) + extra (back (s-r))) * (2*N+1) := by
  let v := back (s-r)
  let B := lost L N v ∪ R.sidesLost N v
  have ht : ((R.part L N r) \ B).card ≤ (R.part L N s).card := by
    refine card_le_card_of_injOn (fun z : Lattice => z+v) ?_ ?_
    · intro z hz
      obtain ⟨hp,hl⟩ := mem_sdiff.mp hz
      obtain ⟨hb,hr⟩ := mem_filter.mp hp
      obtain ⟨hx,hc⟩ := mem_filter.mp hb
      have hm : z+v ∈ sample L N := Classical.byContradiction fun h =>
        hl (mem_union_left _ (lost_mem hx h))
      have hn : R.contains (z+v) := Classical.byContradiction fun h =>
        hl (mem_union_right _ (extra_mem (mem_filter.mp hx).1 hc h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hn⟩,?_⟩
      rw [show reduce Q (z+v) = reduce Q z + reduce Q v by simp [reduce],
        hr,show reduce Q v = s-r from reduce_back _,show r + (s-r) = s by abel]
    intro z _ w _ he
    exact add_right_cancel he
  have hu : R.part L N r ⊆ ((R.part L N r) \ B) ∪ B := by
    intro z hz
    by_cases h : z ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  rw [add_mul]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add ht ((card_union_le _ _).trans
      (Nat.add_le_add (lost_bound hL N v) (R.extra_bound N v)))))

theorem count_sub (R : Rect) (hL : Separate L) (r s : Plane Q) (N : ℕ) :
    R.count L N r - R.count L N s ≤
      (2*((cost L (back (s-r))+extra (back (s-r)):ℕ):ℝ)) * (1/((N:ℝ)+1)) := by
  rw [count,count,← sub_div,div_le_iff₀ (scale_pos _),scale]
  let C := cost L (back (s-r))+extra (back (s-r))
  have hh : ((R.part L N r).card:ℝ) ≤ (R.part L N s).card + (C:ℝ)*(2*N+1) := by
    exact_mod_cast R.compare hL r s N
  rw [sub_le_iff_le_add,add_comm]
  refine hh.trans (add_le_add le_rfl ?_)
  change (C:ℝ) * (2*N+1) ≤ 2*C * (1/((N:ℝ)+1)) * ((N:ℝ)+1)^2
  calc
    _ ≤ C * (2*((N:ℝ)+1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

end Rect

theorem rect_diff {ι : Type} {F : Filter ι} {N : ι → ℕ} (hn : Tendsto N F atTop)
    (R : ι → Rect) {L : Eight → Lattice} (hL : Separate L) {Q : ℕ} (r s : Plane Q) :
    Tendsto (fun k => (R k).count L (N k) r - (R k).count L (N k) s) F (𝓝 0) := by
  have ht (a b : Plane Q) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn).const_mul
    (2*((cost L (back (b-a))+Rect.extra (back (b-a)):ℕ):ℝ))
  have h₁ := (ht s r).neg
  have h₂ := ht r s
  simp only [mul_zero,neg_zero] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun k => ?_)
    (fun k => (R k).count_sub hL r s (N k))
  simpa only [neg_sub] using! neg_le_neg ((R k).count_sub hL s r (N k))

end Pythagorean.Drift

