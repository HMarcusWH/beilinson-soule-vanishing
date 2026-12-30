module

public import BeilinsonSoule.SkewFlows

/-!
Every skew flow on the six overlaps of four spaces with trivial
intersection is a sum of the four triangular currents. The proof
eliminates the first vertex. All four outputs have finite rank as
soon as the inputs have finite rank.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Overlap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem tetra {A B C D : Sub V} (h : A ⊓ B ⊓ C ⊓ D = ⊥)
    {x y z p q r : Tensor V}
    (hx : Inside (A ⊓ B) x) (hy : Inside (A ⊓ C) y) (hz : Inside (A ⊓ D) z)
    (hp : Inside (B ⊓ C) p) (hq : Inside (B ⊓ D) q)
    (eA : x+y+z=0) (eB : -x+p+q=0) (eC : -y-p+r=0) :
    ∃ u v w t : Tensor V,
      Inside (A ⊓ B ⊓ C) u ∧ Inside (A ⊓ B ⊓ D) v ∧
      Inside (A ⊓ C ⊓ D) w ∧ Inside (B ⊓ C ⊓ D) t ∧
      x=u+v ∧ y= -u+w ∧ z= -v-w ∧ p=u+t ∧ q=v-t ∧ r=w+t ∧
      LinearMap.range u ≤ LinearMap.range x := by
  have hc : (A ⊓ B) ⊓ (A ⊓ C) ⊓ (A ⊓ D) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← h]
    exact fun _ e => ⟨⟨e.1.1,e.1.2.2⟩,e.2.2⟩
  obtain ⟨u,hu,hv,hw,range⟩ := split hc hx hy hz eA
  have g : x-u-q = p-u := by
    have e : p+q = x := by
      rw [add_assoc] at eB
      exact neg_add_eq_zero.mp eB |>.symm
    rw [← e]
    abel
  have tm : Inside D (p-u) := by
    rw [← g,sub_eq_add_neg (x-u)]
    exact (hv.mono (inf_le_of_right_le inf_le_right)).add (hq.mono inf_le_right).neg
  have tn : Inside (B ⊓ C) (p-u) := by
    rw [sub_eq_add_neg]
    exact hp.add (hu.mono (B := B ⊓ C) fun _ e => ⟨e.1.2,e.2.2⟩).neg
  refine ⟨u,x-u,y+u,p-u,hu.mono (fun _ e => ⟨e.1,e.2.2⟩),
    hv.mono (fun _ e => ⟨e.1,e.2.2⟩),hw.mono (fun _ e => ⟨e.1,e.2.2⟩),
    tn.inf tm,?_,?_,?_,?_,?_,?_,range⟩
  · abel
  · abel
  · rw [show z = -(x+y) from eq_neg_of_add_eq_zero_right eA]
    abel
  · abel
  · rw [← g]
    abel
  · rw [show r = -(-y-p) from eq_neg_of_add_eq_zero_right eC]
    abel

end BeilinsonSoule.Overlap
