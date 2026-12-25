module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J3Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j3Tree2 : Closed j3G noneTest 0x40000000000000 0x1000000000 0x0 0x0 :=
  splitNode 64
    (fun h => False.elim (blocked (x := 0x40000000000000 &&& j3G 64) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000 &&& j3G 64) (by rfl) h))
    (fun _ _ => j3Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j3Tree1 : Closed j3G noneTest 0x40000000000000 0x0 0x0 0x0 :=
  splitNode 36
    (fun h => False.elim (blocked (x := 0x40000000000000 &&& j3G 36) (by rfl) h))
    (fun _ _ => j3Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j3Tree0 : Closed j3G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 54
    (fun _ => j3Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
