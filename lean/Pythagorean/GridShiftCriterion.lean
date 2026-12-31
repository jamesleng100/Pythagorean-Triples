import Pythagorean.SiteForm
import Pythagorean.SitePair
import Pythagorean.ProbeDensity
import Pythagorean.FacesCriterion

/-!
# Reduction of the face-field hypothesis to simultaneous linear shifts
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Commuting PrimeScale

namespace Faces

variable {d s C : ℕ} {E : Set (Probe d s)}

theorem Site.rich_pair (h : GridShifts) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (he : ¬ Thin C (decode ⁻¹' E)) (m : ℕ) : Site.richPair d s r p m E := by
  obtain ⟨l,n,L,hl,hn,hu,hc,hh⟩ := probe_overlap hp m he
  obtain ⟨Q,hq,hboth⟩ := GridShifts.sample h (ExtraVars d r) hh
  refine ⟨l,n,L+1,Q,hl,hn,hu,hc,hq,?_,?_⟩
  · intro v u i j
    filter_upwards [hboth (Site.linearStep s ((l:ℤ)*n) n v u i j)] with x hx
    rw [← Site.shift_identity _ _ (n:ℤ) v u i j x rfl]
    exact hx.1
  intro v u i j
  filter_upwards [hboth (Site.linearStep s ((l:ℤ)*n) l v u i j)] with x hx
  rw [← Site.shift_identity _ _ (l:ℤ) v u i j x (mul_comm _ _)]
  exact hx.2

theorem field_of_grid_shifts (h : GridShifts) (p : ℕ) [Fact p.Prime] :
    FieldInput p := by
  apply Site.field_of_rich
  intro K _ _ _ η _ d _ w _
  obtain ⟨s,E,C,he,hh⟩ := dense_probes h w
  exact ⟨s,E,hh,Site.rich_pair h _ (Fact.out : p.Prime) he⟩

end Faces

theorem partitionRegular_of_grid_shifts {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hl : Faces.GridShifts)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], DiffusePrincipal (ZMod p))
    (hu₂ : DiffusePrincipal ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_faces hp ha (fun p _ => Faces.field_of_grid_shifts hl p) hu₁ hu₂ had hr

end Pythagorean

