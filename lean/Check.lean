import Pythagorean
import Lean.Util.CollectAxioms

/- Fail on a new axiom in any project module, including an indirect
   dependency of a theorem which is not printed individually below. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Pythagorean).isPrefixOf mod then
      for info in data.constants do
        match info with
        | .axiomInfo d => throwError "Project axiom {d.name}"
        | .thmInfo d =>
          checked := checked + 1
          for ax in ← collectAxioms d.name do
            unless [`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} used by {d.name}"
        | _ => pure ()
  if checked == 0 then throwError "No project theorems found"
  logInfo m!"Audited {checked} imported theorem declarations, including generated lemmas."

#print axioms Pythagorean.Param.identity
#print axioms Pythagorean.hasTriple_of_param
#print axioms Pythagorean.one_colour
#print axioms Pythagorean.avoiding_nonempty
#print axioms Pythagorean.Shift.no_return
#print axioms Pythagorean.finite_obstruction_iff
#print axioms Pythagorean.Triple.parametrize
#print axioms Pythagorean.Invariant.invariant_cluster
#print axioms Pythagorean.Invariant.exists_common_invariant
#print axioms Pythagorean.Action.rescale
#print axioms Pythagorean.uniformShapes_of_colouring
#print axioms Pythagorean.UniformShapes.recurrence
#print axioms Pythagorean.colouring_of_recurrence
#print axioms Pythagorean.uniformShapes_iff
#print axioms Pythagorean.partitionRegular_iff_recurrence
#print axioms Pythagorean.Invariant.split_coordinates
#print axioms Pythagorean.Invariant.exists_ergodic_invariant
#print axioms Pythagorean.colouring_of_ergodic
#print axioms Pythagorean.partitionRegular_iff_ergodic
#print axioms Pythagorean.Reference.second_moment
#print axioms Pythagorean.Reference.projected_bound
#print axioms Pythagorean.Reference.positive_piece
#print axioms Pythagorean.Reference.positive_palette
#print axioms Pythagorean.Reference.phase_sample
#print axioms Pythagorean.Reference.twist_cancel
#print axioms Pythagorean.Reference.phase_geometry
#print axioms Pythagorean.Reference.positive_cell
#print axioms Pythagorean.measurable_block
#print axioms Pythagorean.Joining.positive_block
#print axioms Pythagorean.Reference.reference_cell
#print axioms Pythagorean.Reference.fix_colour
#print axioms Pythagorean.Joining.Supported.closed_relation
#print axioms Pythagorean.Joining.Supported.phase
#print axioms Pythagorean.Reference.small_cell
#print axioms Pythagorean.Reference.conditional_cell
#print axioms Pythagorean.Reference.block_errors
#print axioms Pythagorean.Reference.projection_bounds
#print axioms Pythagorean.Reference.projection_identity
#print axioms Pythagorean.Reference.Means.palette_support
#print axioms Pythagorean.Reference.block_moments
#print axioms Pythagorean.Reference.block_energy
#print axioms Pythagorean.Projected.positive
#print axioms Pythagorean.Joining.Supported.hit
#print axioms Pythagorean.hit_downstairs
#print axioms Pythagorean.Reference.positive_diagonal
#print axioms Pythagorean.HasModels.recurrence
#print axioms Pythagorean.partitionRegular_of_models
#print axioms Pythagorean.Joining.tendsto_boxes
#print axioms Pythagorean.Joining.exists_limit
#print axioms Pythagorean.Weights.supported
#print axioms Pythagorean.WeightedLimit.supported
#print axioms Pythagorean.exists_weighted_joining
#print axioms Pythagorean.Transport.recover_ratio
#print axioms Pythagorean.Transport.continuous_recover
#print axioms Pythagorean.Transport.ratio_measurable
#print axioms Pythagorean.Transport.Linked.power
#print axioms Pythagorean.Reference.continuous_approximation
#print axioms Pythagorean.Reference.simultaneous_approximation
#print axioms Pythagorean.HasModels.of_generated
#print axioms Pythagorean.HasModels.of_linked
#print axioms Pythagorean.simple_approximation
#print axioms Pythagorean.tendsto_integral_setwise
#print axioms Pythagorean.Joining.test_slot
#print axioms Pythagorean.Joining.Boxes.mid_integral
#print axioms Pythagorean.Joining.Boxes.right_integral
#print axioms Pythagorean.Weights.setIntegral
#print axioms Pythagorean.WeightedLimit.mid
#print axioms Pythagorean.WeightedLimit.last
#print axioms Pythagorean.relative_bound
#print axioms Pythagorean.WeightedLimit.stable
#print axioms Pythagorean.WeightedLimit.cancel
#print axioms Pythagorean.WeightedLimit.projected
#print axioms Pythagorean.WeightedLimit.pairBound
#print axioms Pythagorean.WeightedLimit.firstIndependent
#print axioms Pythagorean.HasModels.of_weighted
#print axioms Pythagorean.Transport.assemble_eq
#print axioms Pythagorean.Transport.power_lists
#print axioms Pythagorean.HasModels.of_lists
#print axioms Pythagorean.Relative.PreservesLaw.centered_joint
#print axioms Pythagorean.Relative.PreservesLaw.projection
#print axioms Pythagorean.WeightedLimit.factor
#print axioms Pythagorean.Relative.PreservesLaw.means
#print axioms Pythagorean.Projected.lift
#print axioms Pythagorean.partitionRegular_iff_positive
#print axioms Pythagorean.PartitionRegular.large
#print axioms Pythagorean.Relative.joint_code
#print axioms Pythagorean.HasModels.of_reference
#print axioms Pythagorean.Centered.condExp_zero
#print axioms Pythagorean.Centered.approximate
#print axioms Pythagorean.Weights.square_mean_le
#print axioms Pythagorean.Weights.toReal_apply_law
#print axioms Pythagorean.pairNorm_square
#print axioms Pythagorean.SquareMixing.ratio
#print axioms Pythagorean.Weights.area_le
#print axioms Pythagorean.GridBound.respects
#print axioms Pythagorean.RespectsTriangles.curry
#print axioms Pythagorean.OrdinaryMixing.stable
#print axioms Pythagorean.Copy.Base.first
#print axioms Pythagorean.Copy.Base.second
#print axioms Pythagorean.Copy.Base.preservesLaw
#print axioms Pythagorean.Action.condExp_comp
#print axioms Pythagorean.Copy.Base.diagonal
#print axioms Pythagorean.Copy.Base.same_set
#print axioms Pythagorean.Copy.Base.same_code
#print axioms Pythagorean.Cocycle.preserves
#print axioms Pythagorean.SquareList.linked
#print axioms Pythagorean.Copy.Base.law_over_factor
#print axioms Pythagorean.Copy.Base.invariant
#print axioms Pythagorean.Ordering.left_preserves
#print axioms Pythagorean.Copy.Base.rectangular
#print axioms Pythagorean.Copy.Base.test_all
#print axioms Pythagorean.zero_on_prod
#print axioms Pythagorean.zero_on_block
#print axioms Pythagorean.Copy.Base.tensor_bound
#print axioms Pythagorean.Copy.Base.tensor_limit
#print axioms Pythagorean.Copy.Base.slot_zero
#print axioms Pythagorean.Copy.Base.stable
#print axioms Pythagorean.HasModels.of_stable_reference
#print axioms Pythagorean.HasModels.of_copy
#print axioms Pythagorean.Ordering.measurable_perm
#print axioms Pythagorean.Ordering.orders_preserved
#print axioms Pythagorean.Ordering.transported
#print axioms Pythagorean.Action.invariant_core
#print axioms Pythagorean.Cocycle.repair
#print axioms Pythagorean.Reference.colourMeans_spec
#print axioms Pythagorean.FirstProperty.palette
#print axioms Pythagorean.HasModels.of_squares
#print axioms Pythagorean.SquareExtension.models
#print axioms Pythagorean.SquareFactorProperty.models
#print axioms Pythagorean.partitionRegular_of_squares
#print axioms Pythagorean.WeightedLimit.action
#print axioms Pythagorean.WeightedLimit.firstLimit
#print axioms Pythagorean.WeightedLimit.pairAction
#print axioms Pythagorean.Relative.Approximable.of_base
#print axioms Pythagorean.Relative.Approximable.inter
#print axioms Pythagorean.Relative.Approximable.translate
#print axioms Pythagorean.Relative.least_closed
#print axioms Pythagorean.Relative.enlarge_invariant
#print axioms Pythagorean.Relative.maximal_separated
#print axioms Pythagorean.Relative.separated_least
#print axioms Pythagorean.Weights.gram
#print axioms Pythagorean.Weights.gram_bound
#print axioms Pythagorean.Relative.Uncorrelated.bound
#print axioms Pythagorean.Relative.Uncorrelated.select_bound
#print axioms Pythagorean.Relative.integral_difference
#print axioms Pythagorean.Relative.translated_difference
#print axioms Pythagorean.Relative.Approximable.orthogonal
#print axioms Pythagorean.Relative.Separated.uncorrelated
#print axioms Pythagorean.Relative.Decomposition.separated
#print axioms Pythagorean.Relative.MixingTest.pull
#print axioms Pythagorean.Relative.MixingTest.products_in
#print axioms Pythagorean.Joining.first_of_separated
#print axioms Pythagorean.WeightedLimit.first_of_decomposition
#print axioms Pythagorean.OppositeProperty.first
#print axioms Pythagorean.LeastSquareProperty.square
#print axioms Pythagorean.partitionRegular_of_least
#print axioms Pythagorean.Weights.uniform_mean
#print axioms Pythagorean.triangle_card_lower
#print axioms Pythagorean.ordinary_respects
#print axioms Pythagorean.denominator
#print axioms Pythagorean.Action.rational_size
#print axioms Pythagorean.Action.constant_size
#print axioms Pythagorean.Labels.Family.integer
#print axioms Pythagorean.Labels.Family.move
#print axioms Pythagorean.Labels.enumerates
#print axioms Pythagorean.Labels.matchPerm_spec
#print axioms Pythagorean.Labels.measurable_matchPerm
#print axioms Pythagorean.Labels.Family.index
#print axioms Pythagorean.Labels.Indexed.one
#print axioms Pythagorean.Labels.Indexed.mul
#print axioms Pythagorean.Labels.Family.extract
#print axioms Pythagorean.Labels.FiniteOrbit.family
#print axioms Pythagorean.Labels.FiniteOrbit.extract
#print axioms Pythagorean.Labels.forward_mul
#print axioms Pythagorean.Labels.forward_transport
#print axioms Pythagorean.Labels.forward_integral
#print axioms Pythagorean.PhaseList.generates
#print axioms Pythagorean.Visible.measurable
#print axioms Pythagorean.phaseFactor_le
#print axioms Pythagorean.SquareExtension.of_visible
#print axioms Pythagorean.Centered.annihilates
#print axioms Pythagorean.Visible.one
#print axioms Pythagorean.Detects.cancels
#print axioms Pythagorean.Labels.ExactFinite.with_errors
#print axioms Pythagorean.Labels.ExactFinite.visible
#print axioms Pythagorean.Rare.dominates
#print axioms Pythagorean.Rare.finiteUnion
#print axioms Pythagorean.Labels.Hull.visible
#print axioms Pythagorean.Labels.LineLaw.powers
#print axioms Pythagorean.Labels.LineLaw.normalized_law
#print axioms Pythagorean.legOne_div_legTwo
#print axioms Pythagorean.Labels.KernelInput.visible
#print axioms Pythagorean.Labels.LineLaw.graph
#print axioms Pythagorean.Labels.Orthogonal.varying
#print axioms Pythagorean.Labels.LineLaw.support
#print axioms Pythagorean.Labels.GraphSignal.not_rare
#print axioms Pythagorean.Labels.GraphSignal.visible
