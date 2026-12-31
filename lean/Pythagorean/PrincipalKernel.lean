import Pythagorean.PrincipalTree

/-!
# The joint group of labels at a fixed depth

Only characters factoring through the chosen prefixes need to be tested.
-/

noncomputable section

namespace Pythagorean.Principal

variable {I G A : Type} [CommGroup G] [CommGroup A]

theorem same_map {f : G →* A} {H : Subgroup G} (h : f.ker ≤ H) (x y : G) :
    Same (H.map f) (f x) (f y) ↔ Same H x y := by
  rw [Same,← map_div,Same]
  constructor
  · rintro ⟨a,ha,he⟩
    have hh : (x/y)/a ∈ f.ker := by rw [MonoidHom.mem_ker,map_div,he,div_self']
    simpa only [div_mul_cancel] using H.mul_mem (h hh) ha
  exact fun hx => ⟨_,hx,rfl⟩

namespace Tree

variable (T : Tree I G) (k : ℕ)

def joint := ⨅ i, T.prefixAt k i

abbrev LabelsAt := G ⧸ T.joint k

def project : G →* T.LabelsAt k := QuotientGroup.mk' (T.joint k)

def labels (x : I → G) := T.project k ∘ x

def imagePrefix (l : ℕ) (i : I) := (T.prefixAt (min l k) i).map (T.project k)

theorem joint_ker (i : I) {l : ℕ} (h : l ≤ k) : (T.project k).ker ≤ T.prefixAt l i := by
  refine le_trans ?_ (T.smaller i h)
  have hh : T.joint k ≤ T.prefixAt k i := iInf_le _ i
  exact fun _ hx => hh ((QuotientGroup.eq_one_iff _).mp hx)

theorem represents (u : I → T.LabelsAt k) : ∃ x, T.labels k x = u := by
  choose x hx using fun i => QuotientGroup.mk'_surjective (T.joint k) (u i)
  exact ⟨x,funext hx⟩

theorem agrees_iff (l : ℕ) (i : I) (x y : I → G) :
    Same (T.imagePrefix k l i) (T.labels k x i) (T.labels k y i) ↔
    Same (T.prefixAt (min l k) i) (x i) (y i) :=
  same_map (T.joint_ker k i (min_le_right _ _)) _ _

theorem image_pass (l : ℕ) (x : I → G) :
    T.labels k x ∈ T.labels k '' T.pass (min l k) ↔ x ∈ T.pass (min l k) := by
  constructor
  · rintro ⟨y,hy,h⟩
    apply T.stable _ _ _ hy
    intro i
    rw [← T.agrees_iff k l,h]
    exact Same.refl _ _
  exact fun hx => ⟨_,hx,rfl⟩

end Tree

end Pythagorean.Principal

