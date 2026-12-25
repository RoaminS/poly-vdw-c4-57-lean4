module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J7Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j7Tree2 : Closed j7G noneTest 0x40000000 0x1000000000000 0x0 0x0 :=
  splitNode 18
    (fun h => False.elim (blocked (x := 0x40000000 &&& j7G 18) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000000 &&& j7G 18) (by rfl) h))
    (fun _ _ => j7Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j7Tree1 : Closed j7G noneTest 0x40000000 0x0 0x0 0x0 :=
  splitNode 48
    (fun h => False.elim (blocked (x := 0x40000000 &&& j7G 48) (by rfl) h))
    (fun _ _ => j7Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j7Tree0 : Closed j7G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 30
    (fun _ => j7Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
