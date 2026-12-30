import Composition

namespace RE2.Composition.Instance
def input : Source := ⟨"nonuniform_blocks_v1","Q","Z","cohomological","decreasing",("x","y","z"),((0,2),(1,2),(1,2)),((0,1,0),(1,1,1),(0,1,0)),((0,0,0),(1,0,0),(0,0,0))⟩
def bars : Indexed := ⟨"cohomological",⟨"Q","N",(1,2,0),some (1,1,0),(1,2,0)⟩,⟨"Q","N",(1,2,0),none,(0,1,0)⟩,⟨"Q","N",(-1,-2,0),some (0,-1,0),(1,0,0)⟩,⟨"Q","N",(-1,-2,0),none,(-1,-1,0)⟩⟩
theorem evidence : Verified input bars "colimit" "8.2" .crossing :=
  certified .crossing
theorem strong : ∀ m : Int, DegreeStrong input bars m := evidence.convergence
end RE2.Composition.Instance
