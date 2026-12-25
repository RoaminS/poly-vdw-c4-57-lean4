module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J5Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j5Tree2 : Closed j5G noneTest 0x1000000 0x1000000000000000 0x0 0x0 :=
  splitNode 74
    (fun h => False.elim (blocked (x := 0x1000000 &&& j5G 74) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000000000 &&& j5G 74) (by rfl) h))
    (fun _ _ => j5Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j5Tree1 : Closed j5G noneTest 0x1000000 0x0 0x0 0x0 :=
  splitNode 60
    (fun h => False.elim (blocked (x := 0x1000000 &&& j5G 60) (by rfl) h))
    (fun _ _ => j5Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j5Tree0 : Closed j5G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 24
    (fun _ => j5Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
