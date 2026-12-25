module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J4Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j4Tree2 : Closed j4G noneTest 0x100000000 0x20000000000000000000 0x0 0x0 :=
  splitNode 0
    (fun h => False.elim (blocked (x := 0x100000000 &&& j4G 0) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x20000000000000000000 &&& j4G 0) (by rfl) h))
    (fun _ _ => j4Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j4Tree1 : Closed j4G noneTest 0x100000000 0x0 0x0 0x0 :=
  splitNode 77
    (fun h => False.elim (blocked (x := 0x100000000 &&& j4G 77) (by rfl) h))
    (fun _ _ => j4Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j4Tree0 : Closed j4G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 32
    (fun _ => j4Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
