module

public import WeightProof.AllFields

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Change

/-!
Change of rings at chain level. The same homomorphism acts on all
three witnesses, including the witness for the defect of the eigenvalue.
-/

open Certificates Stable

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d r m : ℕ}

theorem representation (ρ : PolyRep r m) :
    (SquareGL.map f m).comp (ρ.gl R) = (ρ.gl S).comp (SquareGL.map f r) :=
  MonoidHom.ext fun g => Units.ext (ρ.natural f g.val).symm

theorem padding (h : r ≤ m) :
    (SquareGL.map f m).comp (SquareGL.pad R h) =
      (SquareGL.pad S h).comp (SquareGL.map f r) :=
  MonoidHom.ext (SquareGL.map_pad f h)

def onCycles (d r : ℕ) :
    Primitive (SquareGL R r) d →ₗ[ℚ] Primitive (SquareGL S r) d :=
  pushPrimitive d (SquareGL.map f r)

theorem onCycles_val (z : Primitive (SquareGL R r) d) :
    (onCycles f d r z).val = push (SquareGL.map f r) z.val := rfl

theorem on_enlarge (h : r ≤ m) (z : Primitive (SquareGL R r) d) :
    onCycles f d m (enlarge (PolyRep.operations R) h z) =
    enlarge (PolyRep.operations S) h (onCycles f d r z) := by
  apply Subtype.ext
  change push (SquareGL.map f m) (push (SquareGL.pad R h) z.val) =
    push (SquareGL.pad S h) (push (SquareGL.map f r) z.val)
  rw [push_push, push_push, padding]

theorem on_rep (ρ : PolyRep r m) (z : Primitive (SquareGL R r) d) :
    onCycles f d m (pushPrimitive d (ρ.gl R) z) =
      pushPrimitive d (ρ.gl S) (onCycles f d r z) := by
  apply Subtype.ext
  change push (SquareGL.map f m) (push (ρ.gl R) z.val) =
    push (ρ.gl S) (push (SquareGL.map f r) z.val)
  rw [push_push, push_push, representation]

theorem on_defect (q : ℕ) (z : Primitive (SquareGL R r) d) :
    onCycles f d (Certificates.size r) (defect (PolyRep.operations R) q z) =
      defect (PolyRep.operations S) q (onCycles f d r z) := by
  simp only [defect, map_sub, map_smul, on_enlarge]
  rw [show (PolyRep.operations R).tensor r = (PolyRep.tensor r).gl R from rfl,
    show (PolyRep.operations R).wedge r = (PolyRep.wedge r).gl R from rfl, on_rep, on_rep]
  rfl

theorem fits (z : Primitive (SquareGL R r) d)
    (hz : FitsAfterPadding (PolyRep.operations R) z) :
    FitsAfterPadding (PolyRep.operations S) (onCycles f d r z) := by
  obtain ⟨m,h,w,hw,e⟩ := hz
  have hw' : push (SquareGL.map f m) w ∈ Graded (SquareGL S m) (d+1) :=
    send_graded (SquareGL.map f m) (map_one _) hw
  refine ⟨m,h,_,hw',?_⟩
  rw [bd_push,e]
  exact congrArg Subtype.val (on_enlarge f h z)

theorem fits_defect (q : ℕ) (z : Primitive (SquareGL R r) d)
    (hz : FitsAfterPadding (PolyRep.operations R) (defect (PolyRep.operations R) q z)) :
    FitsAfterPadding (PolyRep.operations S)
      (defect (PolyRep.operations S) q (onCycles f d r z)) := by
  rw [← on_defect]
  exact fits f _ hz

theorem exists_stable (d : ℕ) :
    ∃ t : K R d →ₗ[ℚ] K S d,
      ∀ n y, t (ι n y) = ι n (pfwd d (SquareGL.map f n) y) := by
  refine lift (fun n => ι n ∘ₗ pfwd d (SquareGL.map f n)) ?_
  intro n m h x
  rw [LinearMap.comp_apply, pfwd_pfwd, padding, ← pfwd_pfwd, compat]
  rfl

def stable (d : ℕ) : K R d →ₗ[ℚ] K S d := (exists_stable f d).choose

theorem on_ι (y : Stage R d r) :
    stable f d (ι r y) = ι r (pfwd d (SquareGL.map f r) y) :=
  (exists_stable f d).choose_spec r y

theorem on_test (ρ : PolyRep r m) (x : Stage R d r) :
    stable f d (Stable.test ρ x) = Stable.test ρ (pfwd d (SquareGL.map f r) x) := by
  simp only [Stable.test,LinearMap.comp_apply,on_ι,pfwd_pfwd,representation]

theorem on_psi (z : K R d) :
    stable f d (Integral.psi R d z) = Integral.psi S d (stable f d z) := by
  obtain ⟨r,_,y,rfl⟩ := Stable.cover 0 z
  rw [on_ι,Integral.psi_ι, Integral.psi_ι]
  simp only [square, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,map_smul,on_test]

theorem on_eigen (q : ℕ) (z : K R d) (hz : Integral.psi R d z = (2:ℚ)^q • z) :
    Integral.psi S d (stable f d z) = (2:ℚ)^q • stable f d z := by
  rw [← on_psi,hz,map_smul]

end WeightProof.Change
