# What is claimed: the snake always wins. This file and the rules in SPEC.bend
# are all there is to read. The rest is code that the laws only ask questions,
# and what it answers cannot bend the rules. PROOF.bend proves both laws.
#
#   bend PROOF.bend

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./run.bend as R

# A game by the rules. Every turn brings advice for the player, and a wish for
# where the next apple goes. The player, `think`, sees the game and names a cell.
# Only `S.move` changes the game.
def play(turns: List<&2, P.Turn>, +w: Nat, +h: Nat, +k: Nat, mind: P.Mind, +game: S.Game) -> S.Game:
  match turns:
    case Nil{}:
      game
    case P.Turn{advice, pick} <> rest:
      +choice = P.think(w, h, k, advice, mind, game)
      play(rest, w, h, k, P.mind(choice), S.move(w, h, P.cell(choice), pick, game))

# the same from the opening, on a board of 2+a columns and 2+2b rows
def whole(+a: Nat, +b: Nat, +k: Nat, +apple: S.Cell, turns: List<&2, P.Turn>) -> S.Game:
  play(turns, 2n+a, 2n+Nat.double(b), k, B.mind(a, b, k), S.start(2n+a, 2n+Nat.double(b), apple))

# The most moves a w x h game can take. Every cell but the first needs an apple,
# and an apple takes at most k moves on advice and then one lap of the board.
def limit(+w: Nat, +h: Nat, k: Nat) -> Nat:
  Nat.mul(Nat.sub(Nat.mul(h, w), 1n), Nat.add(k, Nat.mul(h, w)))

# LAW: whatever the turns bring, after `limit` of them or more the game is won,
# and the snake covers every cell c of the board
law always_wins:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for +apple: S.Cell
  for +turns: List<&2, P.Turn>
  for enough: S.T(Nat.is_le(limit(2n+a, 2n+Nat.double(b), k), List.length(&2, P.Turn, turns)))
  for +c: S.Cell
  S.T(S.won_over(2n+a, 2n+Nat.double(b), c, whole(a, b, k, apple, turns)))

# LAW: the program plays such a game. Whatever the seed, and with the advisor or
# without it, its game after n ticks is a game as above with some n turns.
law program_plays:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for +smart: Bool
  for +seed: U32
  for +n: Nat
  exs apple: S.Cell
  exs turns: List<&2, P.Turn>
  {n == List.length(&2, P.Turn, turns) : Nat}
    & {whole(a, b, k, apple, turns) == R.game(R.ticks(n, 2n+a, 2n+Nat.double(b), k, smart, R.begin(a, b, k, seed))) : S.Game}
