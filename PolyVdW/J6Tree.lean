module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J6Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j6Tree2 : Closed j6G noneTest 0x10000 0x100000000 0x0 0x0 :=
  splitNode 23
    (fun h => False.elim (blocked (x := 0x10000 &&& j6G 23) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x100000000 &&& j6G 23) (by rfl) h))
    (fun _ _ => j6Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j6Tree1 : Closed j6G noneTest 0x10000 0x0 0x0 0x0 :=
  splitNode 32
    (fun h => False.elim (blocked (x := 0x10000 &&& j6G 32) (by rfl) h))
    (fun _ _ => j6Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j6Tree0 : Closed j6G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 16
    (fun _ => j6Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
