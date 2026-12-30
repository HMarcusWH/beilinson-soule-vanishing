import Research.NormOne
import Research.MovingSymbols
import Research.SymbolReduction
import Research.SymbolDegree
import Research.SymbolAtoms
import Research.DivisorMatrix
import Research.LabelDistribution
import Research.SymbolFrames

set_option autoImplicit false

#print axioms BeilinsonSoule.NormOne.one
#print axioms BeilinsonSoule.NormOne.inverse
#print axioms BeilinsonSoule.NormOne.descend
#print axioms BeilinsonSoule.NormOne.solve
#print axioms BeilinsonSoule.NormOne.trace_unit
#print axioms BeilinsonSoule.NormOne.nsub
#print axioms BeilinsonSoule.NormOne.nsub_complement
#print axioms BeilinsonSoule.NormOne.divided
#print axioms BeilinsonSoule.NormOne.nsub_divided
#print axioms BeilinsonSoule.NormOne.norm_one_sub
#print axioms BeilinsonSoule.NormOne.norm_one_square
#print axioms BeilinsonSoule.NormOne.good_third
#print axioms BeilinsonSoule.NormOne.auxiliary
#print axioms BeilinsonSoule.NormOne.divided_sub
#print axioms BeilinsonSoule.NormOne.inverted_cross
#print axioms BeilinsonSoule.NormOne.interpolate
#print axioms BeilinsonSoule.NormOne.same_residue
#print axioms BeilinsonSoule.MovingSymbols.divided_triangle
#print axioms BeilinsonSoule.MovingSymbols.norm_symbol
#print axioms BeilinsonSoule.MovingSymbols.flip
#print axioms BeilinsonSoule.MovingSymbols.invert
#print axioms BeilinsonSoule.MovingSymbols.conjugate
#print axioms BeilinsonSoule.MovingSymbols.five
#print axioms BeilinsonSoule.MovingSymbols.alt_complement
#print axioms BeilinsonSoule.MovingSymbols.alt_inverse
#print axioms BeilinsonSoule.MovingSymbols.map_alt
#print axioms BeilinsonSoule.MovingSymbols.auxiliary
#print axioms BeilinsonSoule.MovingSymbols.distribution
#print axioms BeilinsonSoule.SymbolReduction.flip
#print axioms BeilinsonSoule.SymbolReduction.cone
#print axioms BeilinsonSoule.SymbolReduction.coned
#print axioms BeilinsonSoule.SymbolReduction.transport
#print axioms BeilinsonSoule.SymbolReduction.decompose
#print axioms BeilinsonSoule.SymbolReduction.preserve
#print axioms BeilinsonSoule.SymbolReduction.distribute
#print axioms BeilinsonSoule.SymbolReduction.from_generators
#print axioms BeilinsonSoule.SymbolReduction.generate
#print axioms BeilinsonSoule.SymbolReduction.bounded
#print axioms BeilinsonSoule.SymbolDegree.affine_zero
#print axioms BeilinsonSoule.SymbolDegree.affine_one
#print axioms BeilinsonSoule.SymbolDegree.constant
#print axioms BeilinsonSoule.SymbolDegree.linear
#print axioms BeilinsonSoule.SymbolDegree.flip_le
#print axioms BeilinsonSoule.SymbolDegree.estimate
#print axioms BeilinsonSoule.SymbolDegree.quadratic
#print axioms BeilinsonSoule.SymbolDegree.cross_diff
#print axioms BeilinsonSoule.SymbolDegree.top_term
#print axioms BeilinsonSoule.SymbolDegree.one_constant
#print axioms BeilinsonSoule.SymbolAtoms.inv
#print axioms BeilinsonSoule.SymbolAtoms.reflection
#print axioms BeilinsonSoule.SymbolAtoms.at_one
#print axioms BeilinsonSoule.SymbolAtoms.single
#print axioms BeilinsonSoule.SymbolAtoms.negative
#print axioms BeilinsonSoule.SymbolAtoms.pair_diff
#print axioms BeilinsonSoule.SymbolAtoms.pair_sum
#print axioms BeilinsonSoule.SymbolAtoms.triple_diff
#print axioms BeilinsonSoule.SymbolAtoms.triple_sum
#print axioms BeilinsonSoule.SymbolAtoms.quartic_diff
#print axioms BeilinsonSoule.SymbolAtoms.bridge
#print axioms BeilinsonSoule.SymbolAtoms.pole
#print axioms BeilinsonSoule.SymbolAtoms.shift
#print axioms BeilinsonSoule.SymbolAtoms.shifted_pair
#print axioms BeilinsonSoule.SymbolAtoms.shifted_orbit
#print axioms BeilinsonSoule.DivisorMatrix.fixed
#print axioms BeilinsonSoule.DivisorMatrix.diagonal
#print axioms BeilinsonSoule.DivisorMatrix.off_diagonal
#print axioms BeilinsonSoule.DivisorMatrix.unique_pair
#print axioms BeilinsonSoule.DivisorMatrix.right_inverse
#print axioms BeilinsonSoule.DivisorMatrix.residual_ker
#print axioms BeilinsonSoule.DivisorMatrix.on_ker
#print axioms BeilinsonSoule.DivisorMatrix.factors
#print axioms BeilinsonSoule.DivisorMatrix.correction_unique
#print axioms BeilinsonSoule.DivisorMatrix.finite_rows
#print axioms BeilinsonSoule.DivisorMatrix.detect
#print axioms BeilinsonSoule.LabelDistribution.powers
#print axioms BeilinsonSoule.LabelDistribution.rigid
#print axioms BeilinsonSoule.LabelDistribution.square_test
#print axioms BeilinsonSoule.LabelDistribution.frobenius_test
#print axioms BeilinsonSoule.LabelDistribution.faithful
#print axioms BeilinsonSoule.LabelDistribution.mixed
#print axioms BeilinsonSoule.SymbolFrames.swap_first
#print axioms BeilinsonSoule.SymbolFrames.swap_third
#print axioms BeilinsonSoule.SymbolFrames.product
#print axioms BeilinsonSoule.SymbolFrames.recover
#print axioms BeilinsonSoule.SymbolFrames.square_edge
#print axioms BeilinsonSoule.SymbolFrames.edge
#print axioms BeilinsonSoule.SymbolFrames.odd_loop
