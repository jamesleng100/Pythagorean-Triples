import Pythagorean.PrincipalKernel

/-!
# Descending a prefix tree to the joint group of labels
-/

noncomputable section

namespace Pythagorean.Principal.Tree

variable {I G : Type} [CommGroup G] (T : Tree I G) (k : ℕ)

theorem truncated_affine (l : ℕ) (x y z : I → G) (hx : x ∈ T.pass (min (l+1) k))
    (hy : y ∈ T.pass (min (l+1) k)) (hz : z ∈ T.pass (min (l+1) k))
    (hxy : T.agrees (min l k) x y) (hzy : T.agrees (min l k) z y) :
    x / y * z ∈ T.pass (min (l+1) k) := by
  by_cases hl : l < k
  · rw [min_eq_left hl.le] at hxy hzy
    rw [min_eq_left hl] at hx hy hz ⊢
    exact T.affine l _ _ _ hx hy hz hxy hzy
  have he : min l k = min (l+1) k := by omega
  rw [he] at hxy
  refine T.stable _ _ _ hz (fun i => Same.symm ?_)
  change x i / y i * z i / z i ∈ T.prefixAt (min (l+1) k) i
  rw [mul_div_cancel_right]
  exact hxy i

def descend : Tree I (T.LabelsAt k) where
  prefixAt := T.imagePrefix k
  pass l := T.labels k '' T.pass (min l k)
  start i := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (T.joint k) a
    exact ⟨x,by rw [Nat.zero_min,T.start]; exact Subgroup.mem_top _,rfl⟩
  smaller i := by
    intro a b h
    exact Subgroup.map_mono (T.smaller i (min_le_min_right k h))
  down := fun _ _ h => Set.image_mono (T.down (min_le_min_right k h))
  stable := by
    rintro l _ v ⟨x,hx,rfl⟩ h
    obtain ⟨y,rfl⟩ := T.represents k v
    exact ⟨y,T.stable _ _ _ hx (fun i => (T.agrees_iff k l i x y).mp (h i)),rfl⟩
  forced := by
    rintro l _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ i h
    exact (T.agrees_iff k l i x y).mpr (T.forced _ _ _ hx hy i
      (fun j hj => (T.agrees_iff k l j x y).mp (h j hj)))
  affine := by
    rintro l _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩ hxy hzy
    refine ⟨x/y*z,T.truncated_affine k l x y z hx hy hz
      (fun i => (T.agrees_iff k l i x y).mp (hxy i))
      (fun i => (T.agrees_iff k l i z y).mp (hzy i)),?_⟩
    funext i
    simp only [labels,Function.comp_apply,Pi.mul_apply,Pi.div_apply,map_mul,map_div]

theorem descend_pass (x : I → G) :
    T.labels k x ∈ (T.descend k).pass k ↔ x ∈ T.pass k := by
  change T.labels k x ∈ T.labels k '' T.pass (min k k) ↔ _
  rw [T.image_pass,min_self]

theorem descend_agrees (x y : I → G) :
    (T.descend k).agrees k (T.labels k x) (T.labels k y) ↔ T.agrees k x y := by
  unfold agrees
  apply forall_congr'
  intro i
  change Same (T.imagePrefix k k i) _ _ ↔ _
  rw [T.agrees_iff,min_self]

end Pythagorean.Principal.Tree

