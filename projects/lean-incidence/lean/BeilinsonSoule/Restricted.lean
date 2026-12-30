module

public import Init

/-! Signed orbit restriction for the simultaneous switch correction.
Riemann Encabulator 2.0.0-alpha.11 generated the two decisions.
Reproduce with roadmap/closed_panels.py. These equations use
twelve coordinates, not arbitrary 540-coordinate vectors. -/

@[expose] public section

namespace BeilinsonSoule.Restricted.Times4
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ¬ (∃ (d _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 _x9 _x10 _x11 : Int), d = 1 ∧
    (1) * _x0 + (2) * _x1 = (0) * d ∧
    (2) * _x0 + (1) * _x2 = (0) * d ∧
    (2) * _x2 + (1) * _x3 = (0) * d ∧
    (1) * _x4 + (2) * _x5 = (0) * d ∧
    (1) * _x2 + (-2) * _x4 = (0) * d ∧
    (1) * _x0 + (1) * _x4 = (0) * d ∧
    (1) * _x6 + (1) * _x7 = (0) * d ∧
    (1) * _x4 + (-2) * _x6 = (0) * d ∧
    (1) * _x0 + (-2) * _x7 = (0) * d ∧
    (1) * _x6 + (-1) * _x8 + (-1) * _x9 = (0) * d ∧
    (1) * _x8 + (1) * _x10 = (0) * d ∧
    (1) * _x1 + (1) * _x7 = (0) * d ∧
    (1) * _x5 + (1) * _x6 = (0) * d ∧
    (1) * _x5 + (-1) * _x9 + (-1) * _x11 = (0) * d ∧
    (1) * _x3 = (4) * d ∧
    (1) * _x11 = (0) * d) := by
  rintro ⟨d, _x0, _x1, _x2, _x3, _x4, _x5, _x6, _x7, _x8, _x9, _x10, _x11, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  omega
end BeilinsonSoule.Restricted.Times4

#print axioms BeilinsonSoule.Restricted.Times4.decision

namespace BeilinsonSoule.Restricted.Times8
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem decision : ∃ (d _x0 _x1 _x2 _x3 _x4 _x5 _x6 _x7 _x8 _x9 _x10 _x11 : Int), d = 1 ∧
    (1) * _x0 + (2) * _x1 = (0) * d ∧
    (2) * _x0 + (1) * _x2 = (0) * d ∧
    (2) * _x2 + (1) * _x3 = (0) * d ∧
    (1) * _x4 + (2) * _x5 = (0) * d ∧
    (1) * _x2 + (-2) * _x4 = (0) * d ∧
    (1) * _x0 + (1) * _x4 = (0) * d ∧
    (1) * _x6 + (1) * _x7 = (0) * d ∧
    (1) * _x4 + (-2) * _x6 = (0) * d ∧
    (1) * _x0 + (-2) * _x7 = (0) * d ∧
    (1) * _x6 + (-1) * _x8 + (-1) * _x9 = (0) * d ∧
    (1) * _x8 + (1) * _x10 = (0) * d ∧
    (1) * _x1 + (1) * _x7 = (0) * d ∧
    (1) * _x5 + (1) * _x6 = (0) * d ∧
    (1) * _x5 + (-1) * _x9 + (-1) * _x11 = (0) * d ∧
    (1) * _x3 = (8) * d ∧
    (1) * _x11 = (0) * d := by
  exact ⟨(1 : Int), (2 : Int), (-1 : Int), (-4 : Int), (8 : Int), (-2 : Int), (1 : Int), (-1 : Int), (1 : Int), (-2 : Int), (1 : Int), (2 : Int), (0 : Int), by decide⟩
end BeilinsonSoule.Restricted.Times8

#print axioms BeilinsonSoule.Restricted.Times8.decision
