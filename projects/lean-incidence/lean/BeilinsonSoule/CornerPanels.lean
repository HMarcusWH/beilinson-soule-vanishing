module

public import Init

/-! Encabulator alpha.11. Decisions for the five finite additive
presentations of the square-complex example. The interpretation
of the named classes and the geometry are separate calculations.
Replay with roadmap/corners.py. -/

@[expose] public section

namespace BeilinsonSoule.CornerPanels.Full
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ¬ (∃ (d _x0 _x1 _x2 _x3 _x4 _x5 : Int), d = 1 ∧
    (1) * _x0 = (1) * d ∧
    (-1) * _x0 + (1) * _x1 = (0) * d ∧
    (-1) * _x0 + (1) * _x2 = (0) * d ∧
    (-1) * _x1 = (0) * d ∧
    (-1) * _x1 = (0) * d ∧
    (-1) * _x2 = (0) * d ∧
    (-1) * _x2 = (0) * d ∧
    (1) * _x3 = (-1) * d ∧
    (-1) * _x3 + (1) * _x4 = (0) * d ∧
    (-1) * _x3 + (1) * _x5 = (0) * d ∧
    (-1) * _x4 = (0) * d ∧
    (-1) * _x4 = (0) * d ∧
    (-1) * _x5 = (0) * d ∧
    (-1) * _x5 = (0) * d) := by
  rintro ⟨d, _x0, _x1, _x2, _x3, _x4, _x5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  omega
end BeilinsonSoule.CornerPanels.Full

#print axioms BeilinsonSoule.CornerPanels.Full.decision

namespace BeilinsonSoule.CornerPanels.Dimension
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ∃ (d _x0 : Int), d = 1 ∧
    0 = (0) * d := by
  exact ⟨(1 : Int), (0 : Int), by decide⟩
end BeilinsonSoule.CornerPanels.Dimension

#print axioms BeilinsonSoule.CornerPanels.Dimension.decision

namespace BeilinsonSoule.CornerPanels.Drop0
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ∃ (d _x0 _x1 _x2 _x3 _x4 _x5 : Int), d = 1 ∧
    (1) * _x0 = (1) * d ∧
    (-1) * _x0 + (1) * _x1 = (0) * d ∧
    (-1) * _x0 + (1) * _x2 = (0) * d ∧
    (-1) * _x1 + (-1) * _x4 = (0) * d ∧
    (-1) * _x1 + (-1) * _x4 = (0) * d ∧
    (-1) * _x2 + (-1) * _x5 = (0) * d ∧
    (-1) * _x2 + (-1) * _x5 = (0) * d ∧
    (1) * _x3 = (-1) * d ∧
    (-1) * _x3 + (1) * _x4 = (0) * d ∧
    (-1) * _x3 + (1) * _x5 = (0) * d := by
  exact ⟨(1 : Int), (1 : Int), (1 : Int), (1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), by decide⟩
end BeilinsonSoule.CornerPanels.Drop0

#print axioms BeilinsonSoule.CornerPanels.Drop0.decision

namespace BeilinsonSoule.CornerPanels.Drop1
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ∃ (d _x0 _x1 _x2 _x3 _x4 _x5 : Int), d = 1 ∧
    (1) * _x0 = (1) * d ∧
    (-1) * _x0 + (1) * _x1 = (0) * d ∧
    (-1) * _x0 + (1) * _x2 = (0) * d ∧
    (-1) * _x1 + (-1) * _x5 = (0) * d ∧
    (-1) * _x1 + (-1) * _x5 = (0) * d ∧
    (-1) * _x2 + (-1) * _x4 = (0) * d ∧
    (-1) * _x2 + (-1) * _x4 = (0) * d ∧
    (1) * _x3 = (-1) * d ∧
    (-1) * _x3 + (1) * _x4 = (0) * d ∧
    (-1) * _x3 + (1) * _x5 = (0) * d := by
  exact ⟨(1 : Int), (1 : Int), (1 : Int), (1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), by decide⟩
end BeilinsonSoule.CornerPanels.Drop1

#print axioms BeilinsonSoule.CornerPanels.Drop1.decision

namespace BeilinsonSoule.CornerPanels.Drop2
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ∃ (d _x0 _x1 _x2 _x3 _x4 _x5 : Int), d = 1 ∧
    (1) * _x0 = (1) * d ∧
    (-1) * _x0 + (1) * _x1 = (0) * d ∧
    (-1) * _x0 + (1) * _x2 = (0) * d ∧
    (-1) * _x1 + (-1) * _x4 = (0) * d ∧
    (-1) * _x1 + (-1) * _x4 = (0) * d ∧
    (-1) * _x2 + (-1) * _x5 = (0) * d ∧
    (-1) * _x2 + (-1) * _x5 = (0) * d ∧
    (1) * _x3 = (-1) * d ∧
    (-1) * _x3 + (1) * _x4 = (0) * d ∧
    (-1) * _x3 + (1) * _x5 = (0) * d := by
  exact ⟨(1 : Int), (1 : Int), (1 : Int), (1 : Int), (-1 : Int), (-1 : Int), (-1 : Int), by decide⟩
end BeilinsonSoule.CornerPanels.Drop2

#print axioms BeilinsonSoule.CornerPanels.Drop2.decision
