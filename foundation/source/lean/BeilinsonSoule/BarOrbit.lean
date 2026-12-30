module

public import BeilinsonSoule.BarHomotopy

/-!
The normalized homogeneous bar complex in orbit coordinates.
The output is an actual finitely supported rational chain.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Classical

variable {G : Type*} [Group G]

def trans (g : G) : Chain G →ₗ[ℚ] Chain G := push (g * ·)

def canon : List G → List G
  | [] => []
  | x::w => (x::w).map (x⁻¹ * ·)

def norm : Chain G →ₗ[ℚ] Chain G := extend (fun w => if Degenerate w then 0 else b (canon w))

theorem norm_b (w : List G) :
    norm (b w) = if Degenerate w then 0 else b (canon w) := eval _ _

theorem deg_map {X Y : Type*} (f : X → Y) {w : List X} (h : Degenerate w) :
    Degenerate (w.map f) := by
  induction h with
  | double x w => exact .double _ _
  | cons x _ ih => exact .cons _ ih

theorem deg_trans (g : G) (w : List G) :
    Degenerate (w.map (g * ·)) ↔ Degenerate w := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def] using deg_map (g⁻¹ * ·) h
  · exact deg_map _

theorem canon_trans (g : G) (w : List G) :
    canon (w.map (g * ·)) = canon w := by
  cases w with
  | nil => rfl
  | cons x w =>
    have e : (fun y => (g*x)⁻¹*y) ∘ (g * ·) = (x⁻¹ * ·) := by
      funext y
      simp [mul_assoc]
    rw [List.map_cons, canon, canon, ← List.map_cons, List.map_map, e]

theorem norm_trans (g : G) (z : Chain G) : norm (trans g z) = norm z := by
  apply on_words (norm.comp (trans g)) norm _ z
  intro w
  rw [LinearMap.comp_apply, trans, push_b, norm_b, norm_b, canon_trans]
  simp only [deg_trans]

theorem norm_deg {z : Chain G} (h : Over Degenerate z) : norm z = 0 := by
  apply over_vanish h
  intro w hw
  exact ite_eq_left hw

theorem trans_b (g : G) (w : List G) : trans g (b w) = b (w.map (g * ·)) := push_b _ _

theorem trans_comp (g h : G) (z : Chain G) :
    trans g (trans h z) = trans (g*h) z := by
  simp [trans, push_comp, Function.comp_def, mul_assoc]

theorem trans_one (z : Chain G) : trans 1 z = z := by
  apply on_words (trans 1) LinearMap.id _ z
  intro w
  simp [trans_b]

/-- Word length N corresponds to homological degree N-1. -/
def Cycle (N : ℕ) (z : Chain G) := Len N z ∧ norm (d z) = 0

def Bounds (N : ℕ) (z : Chain G) :=
  ∃ h : Chain G, Len (N+1) h ∧ norm (d h) = norm z

variable [DecidableEq G]

namespace Colors

variable (P : Colors (Finset G) G) (cols : List ℕ)
  (natural : ∀ g : G, P.Natural (Finset.image (g * ·)) (g * ·))

include natural in
theorem hom_normal {n : ℕ} {w : List G} (len : w.length = n) (h : P.Allowed cols w) :
    norm (P.hom cols n w) = norm (extend (P.hom cols n) (norm (b w))) := by
  rw [norm_b]
  split
  · next deg => rw [map_zero, map_zero]; exact norm_deg (P.hom_deg cols len deg)
  · rw [eval]
    cases w with
    | nil => rfl
    | cons x v =>
      rw [canon, P.hom_map cols (natural x⁻¹) len h]
      exact (norm_trans _ _).symm

omit [Group G] in
theorem allowed_d {n : ℕ} {z : Chain G}
    (h : Over (fun w => w.length = n ∧ P.Allowed cols w) z) :
    Over (fun w => w.length = n-1 ∧ P.Allowed cols w) (d z) := by
  refine h.bind d ?_
  intro w hw
  rw [d_b]
  refine (over_faces w).weaken ?_
  intro u hu
  exact ⟨by omega, hw.2.sub hu.1⟩

include natural in
theorem solves_hom {n : ℕ} {z : Chain G} (cy : Cycle n z) (allow : Over (P.Allowed cols) z)
    (short : P.slots cols < n) :
    Len (n+1) (extend (P.hom cols n) z) ∧ norm (d (extend (P.hom cols n) z)) = norm z := by
  have h : Over (fun w => w.length = n ∧ P.Allowed cols w) z :=
    fun w hw => ⟨cy.1 w hw, allow w hw⟩
  let L := extend (P.hom cols n)
  let K := extend (P.hom cols (n-1))
  change Len (n+1) (L z) ∧ norm (d (L z)) = norm z
  constructor
  · refine h.bind L ?_
    intro w hw
    rw [show L = extend (P.hom cols n) from rfl, eval]
    exact P.hom_len cols hw.1 hw.2
  · have e : d (L z) = z - K (d z) := by
      suffices e' : d (L z) = ((LinearMap.id : Chain G →ₗ[ℚ] Chain G) - K.comp d) z by
        simpa using e'
      refine h.ext (d.comp L) _ ?_
      intro w hw
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, L, K, eval, d_b]
      rw [P.hom_d cols hw.1 hw.2, P.proj_zero cols hw.1 hw.2 short, sub_zero]
    have t : norm (K (d z)) = norm (K (norm (d z))) := by
      refine (P.allowed_d cols h).ext (norm.comp K) ((norm.comp K).comp norm) ?_
      intro w hw
      simp only [LinearMap.comp_apply, K, eval]
      exact P.hom_normal cols natural hw.1 hw.2
    rw [e, map_sub, t, cy.2, map_zero, map_zero, sub_zero]

end Colors
end BeilinsonSoule.Bar
