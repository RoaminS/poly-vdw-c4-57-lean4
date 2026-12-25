module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Data

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j7Leaf3 : Closed j7G noneTest 0x40000000 0x1000000000000 0x40000 0x0 :=
  byRun 260 0x1001001000f0066015000c001804200d802a0060024 (by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkNatLit 1)))

end Arxiv2611_14913
