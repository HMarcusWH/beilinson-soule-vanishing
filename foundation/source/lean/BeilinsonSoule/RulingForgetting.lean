module

public import BeilinsonSoule.RulingDiagram

/-!
Comparison after forgetting the projection point. The maps of diagrams
and lifting of vertex classes are hypotheses. Relative cycles are given
by a cycle upstairs and a specified filling of its image downstairs.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Plane

variable {X Y : ℕ → ℕ → Type*} [∀ i j, AddCommGroup (X i j)]
  [∀ i j, AddCommGroup (Y i j)]

namespace Diagram

variable {A : Diagram X} {B : Diagram Y}

structure Change (A : Diagram X) (B : Diagram Y) where
  f : ∀ i j, X i j →+ Y i j
  hor : ∀ i j x, B.h i j (f (i+1) j x) = f i j (A.h i j x)
  ver : ∀ i j x, B.v i j (f i (j+1) x) = f i j (A.v i j x)

theorem sub_related {b b' : X 4 0} {a a' : X 0 3}
    (r : A.related b a) (s : A.related b' a') :
    A.related (b-b') (a-a') := by
  obtain ⟨z,c,u,hz,hc,hu,ha⟩ := r
  obtain ⟨z',c',u',hz',hc',hu',ha'⟩ := s
  refine ⟨z-z', c-c', u-u', ?_, ?_, ?_, ?_⟩
  · rw [map_sub,hz,hz',map_sub]
  · rw [map_sub,hc,hc',map_sub]
  · rw [map_sub,hu,hu',map_sub]
  · rw [map_sub,ha,ha']

theorem vertex_related (t : X 1 3) (ht : A.v 1 2 t = 0) :
    A.related 0 (A.h 0 3 t) :=
  ⟨0,0,t,by rw [map_zero,map_zero],by rw [map_zero,map_zero],by rw [map_zero,ht],rfl⟩

namespace Change

variable (P : Change A B)

theorem natural {b : X 4 0} {a : X 0 3} (r : A.related b a) :
    B.related (P.f 4 0 b) (P.f 0 3 a) := by
  obtain ⟨z,c,u,hz,hc,hu,ha⟩ := r
  refine ⟨P.f 3 1 z,P.f 2 2 c,P.f 1 3 u,?_,?_,?_,?_⟩
  · rw [P.ver,hz,P.hor]
  · rw [P.ver,hc,P.hor]
  · rw [P.ver,hu,P.hor]
  · rw [P.hor,ha]

/-- Every cycle of vertices downstairs maps into the image of
vertex cycles upstairs, modulo a boundary in the coefficient row. -/
def vertexLift : Prop :=
  ∀ t, B.v 1 2 t = 0 → ∃ p q, A.v 1 2 p = 0 ∧
    B.h 0 3 t = P.f 0 3 (A.h 0 3 p) + B.v 0 3 q

def relative (a : X 0 3) (w : Y 0 4) : Prop :=
  A.v 0 2 a = 0 ∧ P.f 0 3 a = B.v 0 3 w

theorem relative_iff (lift : P.vertexLift) {b : X 4 0} {a : X 0 3}
    (r : A.related b a) :
    B.pentads (P.f 4 0 b) ↔ ∃ a' w, A.related b a' ∧ P.relative a' w := by
  constructor
  · intro hb
    obtain ⟨t,y,ht,hy⟩ := B.to_stabilizers (P.natural r) hb
    obtain ⟨p,q,hp,hq⟩ := lift t ht
    have d := sub_related r (vertex_related p hp)
    rw [sub_zero] at d
    refine ⟨_,q+y,d,A.cycle d,?_⟩
    rw [map_sub,hy,hq,map_add]
    abel
  · rintro ⟨a',w,r',_,hw⟩
    apply B.from_stabilizers (P.natural r')
    exact ⟨0,w,map_zero _,by rw [map_zero,zero_add,hw]⟩

/-- If all relative classes lift back to vertex cycles in the pointed
system, the map on switch quotients is injective on the given class. -/
theorem detect (lift : P.vertexLift)
    (test : ∀ a w, P.relative a w → A.stabilizers a)
    {b : X 4 0} {a : X 0 3} (r : A.related b a)
    (hb : B.pentads (P.f 4 0 b)) : A.pentads b := by
  obtain ⟨a',w,r',h⟩ := (P.relative_iff lift r).mp hb
  exact A.from_stabilizers r' (test _ w h)

end Change
end Diagram

namespace Node

variable {K : Type*} [Field K]

def lift (a b c u v : K) : K × K :=
  (u*c/(a+b*u),v*(a+b*u)^2/c)

def down (u v : K) : K × K := (u*v,u^2*v)

theorem origin (a b c : K) : lift a b c 0 0 = (0,0) := by
  simp [lift]

theorem descends (a b c u v : K) (h : a+b*u ≠ 0) (k : c ≠ 0) :
    let w := lift a b c u v
    down w.1 w.2 = (a*(down u v).1+b*(down u v).2, c*(down u v).2) := by
  dsimp [lift,down]
  apply Prod.ext
  · dsimp
    rw [div_mul_div_comm]
    apply (div_eq_iff (mul_ne_zero h k)).mpr
    ring
  · dsimp
    rw [div_pow,div_mul_div_comm]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 h) k)).mpr
    ring

theorem axes (a b c u v : K) (h : a+b*u ≠ 0) (k : c ≠ 0) :
    ((lift a b c u v).1 = 0 ↔ u = 0) ∧ ((lift a b c u v).2 = 0 ↔ v = 0) := by
  simp [lift,div_eq_zero_iff,h,k]

theorem compose (a b c d e f u v : K) (h : a+b*u ≠ 0) (k : c ≠ 0)
    (m : f ≠ 0) (t : d*a+(d*b+e*c)*u ≠ 0) :
    let w := lift a b c u v
    lift d e f w.1 w.2 = lift (d*a) (d*b+e*c) (f*c) u v := by
  have p : d + e*(u*c/(a+b*u)) = (d*a+(d*b+e*c)*u)/(a+b*u) := by
    apply (eq_div_iff h).mpr
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h]
    ring
  dsimp [lift]
  rw [p]
  apply Prod.ext
  · dsimp
    apply (div_eq_div_iff (div_ne_zero t h) t).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc]
    congr 1
    ring
  · dsimp
    rw [div_pow,div_mul_div_comm]
    apply (div_eq_div_iff m (mul_ne_zero m k)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (mul_ne_zero k (pow_ne_zero 2 h))).mpr
    ring

end Node
end BeilinsonSoule.Plane
