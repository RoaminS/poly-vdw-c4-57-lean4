module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J2Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j2Tree2 : Closed j2G noneTest 0x1000000 0x1000000000000000000 0x0 0x0 :=
  splitNode 48
    (fun h => False.elim (blocked (x := 0x1000000 &&& j2G 48) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000000000000 &&& j2G 48) (by rfl) h))
    (fun _ _ => j2Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j2Tree1 : Closed j2G noneTest 0x1000000 0x0 0x0 0x0 :=
  splitNode 72
    (fun h => False.elim (blocked (x := 0x1000000 &&& j2G 72) (by rfl) h))
    (fun _ _ => j2Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j2Tree0 : Closed j2G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 24
    (fun _ => j2Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
