import Transverse

/-! Cross-check the sensitivity-search winner against the full integer scheme.
Grid 125 is the first box that retains the quadratic interactions.
-/
namespace Finalist
open Grid Transverse

def seed (scale N : ℕ) : Data :=
  let m := (scale : ℤ)*N
  [((1,-1,-1),0,(9*m,0,9*m)), ((-1,1,1),0,(-9*m,0,-9*m)),
   ((1,-1,1),0,(8*m,0,-8*m)), ((-1,1,-1),0,(-8*m,0,8*m)),
   ((1,1,1),0,(-7*m,7*m,0)), ((-1,-1,-1),0,(7*m,-7*m,0))]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem valid : Admissible 97 12 125 1 (seed 1 125) ∧
    Admissible 769 96 125 1 (seed 8 125) := by
  decide +kernel

/-- Executable check only. These readings are not axioms. -/
def readings (scale N : ℕ) : ℤ × ℤ :=
  let v := seed scale N
  let L := 12 * scale
  (readout (run L N v N), readout (run L N (shift v 1) N))

#eval readings 1 125
#eval readings 8 125
end Finalist
#print axioms Finalist.valid
