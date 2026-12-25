module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.J8Part0

@[expose] public section
namespace Arxiv2611_14913
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem j8Tree2 : Closed j8G noneTest 0x100000 0x1000000000 0x0 0x0 :=
  splitNode 27
    (fun h => False.elim (blocked (x := 0x100000 &&& j8G 27) (by rfl) h))
    (fun h => False.elim (blocked (x := 0x1000000000 &&& j8G 27) (by rfl) h))
    (fun _ _ => j8Leaf3)
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j8Tree1 : Closed j8G noneTest 0x100000 0x0 0x0 0x0 :=
  splitNode 36
    (fun h => False.elim (blocked (x := 0x100000 &&& j8G 36) (by rfl) h))
    (fun _ _ => j8Tree2)
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))
theorem j8Tree0 : Closed j8G noneTest 0x0 0x0 0x0 0x0 :=
  splitNode 20
    (fun _ => j8Tree1)
    (fun _ h => False.elim (h rfl rfl))
    (fun _ h => False.elim ((h rfl).2 rfl))
    (fun _ h => False.elim ((h rfl).2.2 rfl))

end Arxiv2611_14913
