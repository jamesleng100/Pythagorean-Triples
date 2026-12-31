import Pythagorean.PrincipalModels
import Pythagorean.FacesCriterion

/-!
# A uniform atom contradicts diffuseness of the initial labels
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian PrimeScale Filter Concentration
open scoped Topology

theorem diffuse_principal {K : Type} [Field K] (ha : CosetAtoms) (hb : Improvement (models K)) :
    DiffusePrincipal K := by
  intro R M _ _ _ _ η hn L hl c v hv hd
  rw [vanishes,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨a,ha',hunif⟩ := uniform_atoms ha hb L hl ε he
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hd a ha')
  filter_upwards [hunif,eventually_ge_atTop 1,eventually_ge_atTop B] with N hN hp hBN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => (flag_bounds _).1) (scale_pos _).le)]
  by_contra! hlarge
  obtain ⟨J,k,f,hj,hf,hagree⟩ := finite_model η hn (2*N)
  have hm : tree J f hf c v ∈ models K :=
    ⟨R,M,inferInstance,inferInstance,inferInstance,inferInstance,J,⟨k,hj⟩,f,hf,c,v,rfl⟩
  have hu := hN _ hm k (hlarge.trans (models_cover hj hf hagree))
  obtain ⟨u,hu'⟩ := models_atom hj hf hagree hv hu hp
  exact (hB (2*N) (by omega) u).not_ge hu'

end Pythagorean.Principal

