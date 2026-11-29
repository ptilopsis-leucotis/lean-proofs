/-
Copyright (c) 2026 Ptilopsis Leucotis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ptilopsis Leucotis
-/

module

/-!
# 三目並べは引き分け

先手をバツ(×、コード中では cross)、後手をマル(○、コード中では circle)とする。
盤面は 9 ビットのビットボード 2 枚(× の位置 `crossMask`、○ の位置 `circleMask`)で表し、
アルファベータ剪定付きミニマックス探索で評価する。
初期盤面から双方が最善を尽くすと引き分けになることを `decide +kernel` で検証する。

評価値は × の勝ち = 1、○ の勝ち = -1、引き分け = 0。
-/

public section

namespace TicTacToe

/-- 勝利パターンのビットマスク。 -/
def winMasks : List UInt32 :=
  [0b111000000, 0b000111000, 0b000000111, -- 横
   0b100100100, 0b010010010, 0b001001001, -- 縦
   0b100010001, 0b001010100]              -- 斜め

/-- `mask` の石がいずれかの勝利パターンを含むか。 -/
def isWin (mask : UInt32) : Bool :=
  winMasks.any (fun w => (mask &&& w) == w)

/-- アルファベータ剪定付きミニマックス法。`fuel` は残りの手数の上限。 -/
def minimax (fuel : Nat) (crossMask circleMask : UInt32) (isCrossTurn : Bool)
    (alpha beta : Int) : Int :=
  if isWin crossMask then 1
  else if isWin circleMask then -1
  else if (crossMask ||| circleMask) == 0b111111111 then 0
  else match fuel with
  | 0 => 0
  | fuel' + 1 =>
    let occupied := crossMask ||| circleMask
    -- 状態: (α, β, 最良値, 打ち切り済みか)
    let step (st : Int × Int × Int × Bool) (i : Nat) : Int × Int × Int × Bool :=
      let bit : UInt32 := 1 <<< i.toUInt32
      if st.2.2.2 || (occupied &&& bit) != 0 then st
      else if isCrossTurn then
        let best := max st.2.2.1 (minimax fuel' (crossMask ||| bit) circleMask false st.1 st.2.1)
        let a := max st.1 best
        (a, st.2.1, best, decide (a ≥ st.2.1))
      else
        let best := min st.2.2.1 (minimax fuel' crossMask (circleMask ||| bit) true st.1 st.2.1)
        let b := min st.2.1 best
        (st.1, b, best, decide (st.1 ≥ b))
    ((List.range 9).foldl step (alpha, beta, if isCrossTurn then -2 else 2, false)).2.2.1
termination_by structural fuel

/-- **定理**:初期盤面 (空) から双方が最善を尽くすと引き分けになる。 -/
theorem tictactoe_best_play_is_draw :
    minimax (fuel := 9) (crossMask := 0) (circleMask := 0) (isCrossTurn := true)
      (alpha := -1) (beta := 1) = 0 := by
  decide +kernel

end TicTacToe
