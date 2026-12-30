import Research.GridScale
import Research.GridMatch
import Research.GridBoxes
import Research.GridIsolate
import Research.GridClean
import Research.GridMarginals
import Research.GridTrace
import Research.GridCuts
import Research.GridCauchy
import Research.GridParameters
import Research.GridCorrection
import Research.GridSimul
import Research.GridMeasures
import Research.GridMoments

set_option autoImplicit false

#print axioms BeilinsonSoule.Grids.diff_expansion
#print axioms BeilinsonSoule.Grids.comp_iff
#print axioms BeilinsonSoule.Grids.cubic_comparison
#print axioms BeilinsonSoule.Grids.regular
#print axioms BeilinsonSoule.Grids.unique_scale
#print axioms BeilinsonSoule.Grids.exists_unique_scale
#print axioms BeilinsonSoule.Grids.unit_transfer
#print axioms BeilinsonSoule.Grids.reciprocal_fst
#print axioms BeilinsonSoule.Grids.reciprocal_snd
#print axioms BeilinsonSoule.Grids.reciprocal_scale
#print axioms BeilinsonSoule.Grids.match_recovers
#print axioms BeilinsonSoule.Grids.match_make
#print axioms BeilinsonSoule.Grids.match_unique
#print axioms BeilinsonSoule.Grids.two_rows
#print axioms BeilinsonSoule.Grids.third_row_forced
#print axioms BeilinsonSoule.Grids.bal_add
#print axioms BeilinsonSoule.Grids.bal_sum
#print axioms BeilinsonSoule.Grids.atom_row
#print axioms BeilinsonSoule.Grids.atom_col
#print axioms BeilinsonSoule.Grids.bal_box
#print axioms BeilinsonSoule.Grids.box_corner
#print axioms BeilinsonSoule.Grids.box_support
#print axioms BeilinsonSoule.Grids.spare
#print axioms BeilinsonSoule.Grids.boxes_meet
#print axioms BeilinsonSoule.Grids.atom_sum
#print axioms BeilinsonSoule.Grids.second
#print axioms BeilinsonSoule.Grids.point
#print axioms BeilinsonSoule.Grids.isolate
#print axioms BeilinsonSoule.Grids.isolate_quad
#print axioms BeilinsonSoule.Grids.all_quad
#print axioms BeilinsonSoule.Grids.neg_error
#print axioms BeilinsonSoule.Grids.signed_box
#print axioms BeilinsonSoule.Grids.box_linear
#print axioms BeilinsonSoule.Grids.bal_clean
#print axioms BeilinsonSoule.Grids.clean_mem
#print axioms BeilinsonSoule.Grids.clean_corner
#print axioms BeilinsonSoule.Grids.zero_moment
#print axioms BeilinsonSoule.Grids.required
#print axioms BeilinsonSoule.Grids.last_in
#print axioms BeilinsonSoule.Grids.boundary
#print axioms BeilinsonSoule.Grids.sufficient
#print axioms BeilinsonSoule.Grids.signed_marginals
#print axioms BeilinsonSoule.Grids.scaled_product
#print axioms BeilinsonSoule.Grids.internal_comp
#print axioms BeilinsonSoule.Grids.sextet_product
#print axioms BeilinsonSoule.Grids.weighted_triple
#print axioms BeilinsonSoule.Grids.inverse_sum
#print axioms BeilinsonSoule.Grids.sextet_trace
#print axioms BeilinsonSoule.Grids.cross_label
#print axioms BeilinsonSoule.Grids.first_internal
#print axioms BeilinsonSoule.Grids.second_internal
#print axioms BeilinsonSoule.Grids.rescale_label
#print axioms BeilinsonSoule.Grids.ratios_product
#print axioms BeilinsonSoule.Grids.ratio_minor
#print axioms BeilinsonSoule.Grids.four_cuts
#print axioms BeilinsonSoule.Grids.half_double
#print axioms BeilinsonSoule.Grids.extract_rectangle
#print axioms BeilinsonSoule.Grids.edge_average
#print axioms BeilinsonSoule.Grids.outside
#print axioms BeilinsonSoule.Grids.remove_exception
#print axioms BeilinsonSoule.Grids.general_increment
#print axioms BeilinsonSoule.Grids.inversion_fixes
#print axioms BeilinsonSoule.Grids.parameter_laws
#print axioms BeilinsonSoule.Grids.recover_u
#print axioms BeilinsonSoule.Grids.recover_v
#print axioms BeilinsonSoule.Grids.recover_parameter
#print axioms BeilinsonSoule.Grids.reciprocal_parameter
#print axioms BeilinsonSoule.Grids.background_product
#print axioms BeilinsonSoule.Grids.background_sum
#print axioms BeilinsonSoule.Grids.background_pin
#print axioms BeilinsonSoule.Grids.parameter_of_scale
#print axioms BeilinsonSoule.Grids.parameter_unique
#print axioms BeilinsonSoule.Grids.background_scale
#print axioms BeilinsonSoule.Grids.changed_D
#print axioms BeilinsonSoule.Grids.change_ratio
#print axioms BeilinsonSoule.Grids.change_product
#print axioms BeilinsonSoule.Grids.choose_change
#print axioms BeilinsonSoule.Grids.eps_ratio
#print axioms BeilinsonSoule.Grids.common_product
#print axioms BeilinsonSoule.Grids.scale_ratio
#print axioms BeilinsonSoule.Grids.relative_epsilon
#print axioms BeilinsonSoule.Grids.relative_depth
#print axioms BeilinsonSoule.Grids.parameter_step
#print axioms BeilinsonSoule.Grids.common_mixed_change
#print axioms BeilinsonSoule.Grids.simultaneous_iff
#print axioms BeilinsonSoule.Grids.same_images
#print axioms BeilinsonSoule.Grids.residual_class
#print axioms BeilinsonSoule.Grids.move_cycle
#print axioms BeilinsonSoule.Grids.move_witness
#print axioms BeilinsonSoule.Grids.total_point
#print axioms BeilinsonSoule.Grids.norm_diff
#print axioms BeilinsonSoule.Grids.center_formula
#print axioms BeilinsonSoule.Grids.mass_space
#print axioms BeilinsonSoule.Grids.joint_atom
#print axioms BeilinsonSoule.Grids.joint_center
#print axioms BeilinsonSoule.Grids.mass_one_criterion
#print axioms BeilinsonSoule.Grids.log_formula
#print axioms BeilinsonSoule.Grids.quad_moment
#print axioms BeilinsonSoule.Grids.remove_origin
#print axioms BeilinsonSoule.Grids.moment_line
#print axioms BeilinsonSoule.Grids.joint_iff
