import Research.HeightJacobian
import Research.HeightBounds
import Research.HeightMinors
import Research.HeightPlaces
import Research.HeightOrders
import Research.HeightLog
import Research.HeightEndpoint
import Research.HeightParameters
import Research.HeightFractions
import Research.HeightLine
import Research.HeightArc
import Research.HeightEqual
import Research.HeightQuotient
import Research.HeightVariables
import Research.HeightIndependence
import Research.HeightTriangles
import Research.HeightTripling
import Research.HeightObstruction
import Research.HeightBasis
import Research.HeightGolden

set_option autoImplicit false

#print axioms BeilinsonSoule.Height.eliminate
#print axioms BeilinsonSoule.Height.bezout
#print axioms BeilinsonSoule.Height.grad_inv
#print axioms BeilinsonSoule.Height.ht_inv
#print axioms BeilinsonSoule.Height.ht_cross
#print axioms BeilinsonSoule.Height.endpoint_grad
#print axioms BeilinsonSoule.Height.on_inv
#print axioms BeilinsonSoule.Height.on_ht
#print axioms BeilinsonSoule.Height.on_g
#print axioms BeilinsonSoule.Height.g_dl
#print axioms BeilinsonSoule.Height.dl_mul
#print axioms BeilinsonSoule.Height.dl_inv
#print axioms BeilinsonSoule.Height.big_grad
#print axioms BeilinsonSoule.Height.upper
#print axioms BeilinsonSoule.Height.on_torus
#print axioms BeilinsonSoule.Height.prod_bound
#print axioms BeilinsonSoule.Height.coeff
#print axioms BeilinsonSoule.Height.root_bound
#print axioms BeilinsonSoule.Height.gp_lower
#print axioms BeilinsonSoule.Height.swap
#print axioms BeilinsonSoule.Height.scale
#print axioms BeilinsonSoule.Height.expand
#print axioms BeilinsonSoule.Height.factor_log
#print axioms BeilinsonSoule.Height.factor_jac
#print axioms BeilinsonSoule.Height.Minors.right
#print axioms BeilinsonSoule.Height.Minors.exchange
#print axioms BeilinsonSoule.Height.fourth_column
#print axioms BeilinsonSoule.Height.make_minors
#print axioms BeilinsonSoule.Height.small_factor
#print axioms BeilinsonSoule.Height.Tests.last
#print axioms BeilinsonSoule.Height.Tests.regular
#print axioms BeilinsonSoule.Height.LocalOrder.ne
#print axioms BeilinsonSoule.Height.LocalOrder.zero
#print axioms BeilinsonSoule.Height.LocalOrder.param
#print axioms BeilinsonSoule.Height.LocalOrder.mul
#print axioms BeilinsonSoule.Height.LocalOrder.inv
#print axioms BeilinsonSoule.Height.LocalOrder.pow
#print axioms BeilinsonSoule.Height.Chart.unit
#print axioms BeilinsonSoule.Height.Chart.nonunit
#print axioms BeilinsonSoule.Height.int_bound
#print axioms BeilinsonSoule.Height.Chart.small
#print axioms BeilinsonSoule.Height.Chart.log_form
#print axioms BeilinsonSoule.Height.det_regular
#print axioms BeilinsonSoule.Height.Chart.small_log
#print axioms BeilinsonSoule.Height.Chart.simple
#print axioms BeilinsonSoule.Height.Chart.test
#print axioms BeilinsonSoule.Height.Chart.regular
#print axioms BeilinsonSoule.Height.log_minor
#print axioms BeilinsonSoule.Height.Chart.param_small
#print axioms BeilinsonSoule.Height.Chart.param_ne
#print axioms BeilinsonSoule.Height.Chart.tangent_small
#print axioms BeilinsonSoule.Height.Chart.cross
#print axioms BeilinsonSoule.Height.Chart.nonzero_mixed
#print axioms BeilinsonSoule.Height.Chart.force
#print axioms BeilinsonSoule.Height.cannot_invert
#print axioms BeilinsonSoule.Height.IntegralAt.add
#print axioms BeilinsonSoule.Height.IntegralAt.mul
#print axioms BeilinsonSoule.Height.IntegralAt.pow
#print axioms BeilinsonSoule.Height.IntegralAt.eval
#print axioms BeilinsonSoule.Height.scaleFirst_first
#print axioms BeilinsonSoule.Height.scaleFirst_other
#print axioms BeilinsonSoule.Height.scaleFirst_jac
#print axioms BeilinsonSoule.Height.Minors.scaled
#print axioms BeilinsonSoule.Height.scaled_parameter
#print axioms BeilinsonSoule.Height.order_exists
#print axioms BeilinsonSoule.Height.finite_order
#print axioms BeilinsonSoule.Height.at_infinity
#print axioms BeilinsonSoule.Height.rational_chart
#print axioms BeilinsonSoule.Height.prime_constant
#print axioms BeilinsonSoule.Height.eval_poly
#print axioms BeilinsonSoule.Height.Adapted.poly
#print axioms BeilinsonSoule.Height.Adapted.prime
#print axioms BeilinsonSoule.Height.Adapted.all_primes
#print axioms BeilinsonSoule.Height.Adapted.infinity
#print axioms BeilinsonSoule.Height.vanish_on_line
#print axioms BeilinsonSoule.Height.Adapted.global_zero
#print axioms BeilinsonSoule.Height.critical_constant
#print axioms BeilinsonSoule.Height.invert_zero
#print axioms BeilinsonSoule.Height.Chart.tangent_ne
#print axioms BeilinsonSoule.Height.unit_close
#print axioms BeilinsonSoule.Height.small_height
#print axioms BeilinsonSoule.Height.Chart.forbid
#print axioms BeilinsonSoule.Height.Adapted.jac_zero
#print axioms BeilinsonSoule.Height.Adapted.at_zero
#print axioms BeilinsonSoule.Height.Adapted.no_generic
#print axioms BeilinsonSoule.QuotientRule.plain
#print axioms BeilinsonSoule.QuotientRule.product
#print axioms BeilinsonSoule.QuotientRule.rule
#print axioms BeilinsonSoule.QuotientRule.add
#print axioms BeilinsonSoule.QuotientRule.mul
#print axioms BeilinsonSoule.QuotientRule.lift_apply
#print axioms BeilinsonSoule.Height.liftD_const
#print axioms BeilinsonSoule.Height.liftD_X
#print axioms BeilinsonSoule.Height.vars_X
#print axioms BeilinsonSoule.Height.vars_tangent
#print axioms BeilinsonSoule.Height.vars_const
#print axioms BeilinsonSoule.Height.vars_left
#print axioms BeilinsonSoule.Height.vars_right
#print axioms BeilinsonSoule.Height.vars_preserve
#print axioms BeilinsonSoule.Height.adapted_vars
#print axioms BeilinsonSoule.Height.pair_generic
#print axioms BeilinsonSoule.Height.no_equal_height
#print axioms BeilinsonSoule.Height.mixed_variables
#print axioms BeilinsonSoule.Height.triangle_product
#print axioms BeilinsonSoule.Height.triangle_normal
#print axioms BeilinsonSoule.Height.triangle_trace
#print axioms BeilinsonSoule.Height.equal_height
#print axioms BeilinsonSoule.Tripling.identity1
#print axioms BeilinsonSoule.Tripling.identity2
#print axioms BeilinsonSoule.Tripling.sum1
#print axioms BeilinsonSoule.Tripling.sum2
#print axioms BeilinsonSoule.Tripling.fraction
#print axioms BeilinsonSoule.Tripling.reciprocals
#print axioms BeilinsonSoule.Tripling.inverted
#print axioms BeilinsonSoule.Tripling.preserves
#print axioms BeilinsonSoule.Tripling.specialize
#print axioms BeilinsonSoule.Tripling.endpoint
#print axioms BeilinsonSoule.Height.triangle_obstruction
#print axioms BeilinsonSoule.Height.extend_values
#print axioms BeilinsonSoule.Height.independent_of_algebraicIndependent
#print axioms BeilinsonSoule.Height.independent_triangle
#print axioms BeilinsonSoule.Golden.invert
#print axioms BeilinsonSoule.Golden.clear
#print axioms BeilinsonSoule.Golden.change
#print axioms BeilinsonSoule.Golden.force
#print axioms BeilinsonSoule.Golden.pair
#print axioms BeilinsonSoule.Golden.simultaneous
#print axioms BeilinsonSoule.Golden.open_factors
