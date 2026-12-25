module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import PolyVdW.Model

@[expose] public section
namespace Arxiv2611_14913

abbrev Paint := ℕ → Fin 4
abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def run (g : ℕ → ℕ) (tr : Test) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | k+1, a,b,c,d,t =>
    let i := t % 16384
    let r := t >>> 14
    if t == 0 then 0 else if i < 4096 then
      let m := g i
      let b0 := if a &&& m == 0 then run g tr k (a ||| (1 <<< i)) b c d r else r
      let b1 := if b &&& m == 0 then run g tr k a (b ||| (1 <<< i)) c d b0 else b0
      let b2 := if c &&& m == 0 then run g tr k a b (c ||| (1 <<< i)) d b1 else b1
      if d &&& m == 0 then run g tr k a b c (d ||| (1 <<< i)) b2 else b2
    else if tr (i-4096) a b c d then r else 0

end Arxiv2611_14913
