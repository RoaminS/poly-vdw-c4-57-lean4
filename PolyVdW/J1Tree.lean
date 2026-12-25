module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J1Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j1Tree4 : Closed j1G noneTest 0x40000040000000000 0x1000000000000001000 0x0 0x0 :=
  splitNode 0
    (fun h => False.elim (blocked (x := 0x40000040000000000 &&& j1G 0) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000000001000 &&& j1G 0) (by rfl) h))
    (fun _ _ => j1Leaf5)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j1Tree3 : Closed j1G noneTest 0x40000000000 0x1000000000000001000 0x0 0x0 :=
  splitNode 66
    (fun _ => j1Tree4)
    (fun h => False.elim (blocked (x := 0x1000000000000001000 &&& j1G 66) (by rfl) h))
    (fun _ _ => j1Leaf11)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j1Tree2 : Closed j1G noneTest 0x40000000000 0x1000000000000000000 0x0 0x0 :=
  splitNode 12
    (fun h => False.elim (blocked (x := 0x40000000000 &&& j1G 12) (by rfl) h))
    (fun _ _ => j1Tree3)
    (fun _ _ => j1Leaf21)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j1Tree1 : Closed j1G noneTest 0x40000000000 0x0 0x0 0x0 :=
  splitNode 72
    (fun h => False.elim (blocked (x := 0x40000000000 &&& j1G 72) (by rfl) h))
    (fun _ _ => j1Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j1Tree0 : Closed j1G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 42
    (fun _ => j1Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
