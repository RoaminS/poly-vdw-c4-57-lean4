module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Data

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j1Leaf5 : Closed j1G noneTest 0x40000040000000000 0x1000000000000001000 0x1 0x0 :=
  byRun 260 0x100c003600f0024006001e (by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkNatLit 1)))
theorem j1Leaf11 : Closed j1G noneTest 0x40000000000 0x1000000000000001000 0x40000000000000000 0x0 :=
  byRun 260 0x101b004e01c80660168060015001800f0036 (by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkNatLit 1)))
theorem j1Leaf21 : Closed j1G noneTest 0x40000000000 0x1000000000000000000 0x1000 0x0 :=
  byRun 260 0x404e00c001201b0024019805a010806000f0018016803c0048030018004e00180240060006001007200d801e0150000 (by
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      goal.assign (← Lean.Meta.mkEqRefl (Lean.mkNatLit 1)))

end Arxiv2611_14913
