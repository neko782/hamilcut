# The opening position: a one-cell snake in the top left corner, holding the
# plain zigzag cycle as its first certificate. The board has 1+v columns and
# 2r rows: column 0 is the way back, and the other v columns are swept row by
# row, two rows at a time.

import Base
import ./SPEC.bend as S
import ./player.bend as P

# (1,y) .. (v,y), then rest
def right(v: Nat, +y: Nat, rest: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match v:
    case 0n:
      rest
    case 1n++p:
      right(p, y, S.Cell{1n+p, y} <> rest)

# (v,y) .. (1,y), then rest
def left(v: Nat, +y: Nat, rest: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match v:
    case 0n:
      rest
    case 1n++p:
      S.Cell{1n+p, y} <> left(p, y, rest)

# (0,1) .. (0,n), then rest
def down(n: Nat, rest: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match n:
    case 0n:
      rest
    case 1n++p:
      down(p, S.Cell{0n, 1n+p} <> rest)

# columns 1 .. v of rows 2r-1 .. 0
def sweep(r: Nat, +v: Nat) -> List<&2, S.Cell>:
  match r:
    case 0n:
      Nil{}
    case 1n++q:
      right(v, 1n+Nat.double(q), left(v, Nat.double(q), sweep(q, v)))

def corner() -> S.Cell:
  S.Cell{0n, 0n}

def zigzag(+v: Nat, +r: Nat) -> List<&2, S.Cell>:
  down(P.pred(Nat.double(r)), sweep(r, v))

# the opening on a (2+a) x (2+2b) board; pick places the first apple
def width(a: Nat) -> Nat:
  2n+a

def height(b: Nat) -> Nat:
  Nat.double(1n+b)

# what the player remembers at first
def mind(+a: Nat, +b: Nat, k: Nat) -> P.Mind:
  P.Mind{P.Cycle{zigzag(1n+a, 1n+b)}, k}

def start(+a: Nat, +b: Nat, k: Nat, +pick: S.Cell) -> P.Player:
  P.Player{S.start(width(a), height(b), pick), P.Cycle{zigzag(1n+a, 1n+b)}, k}
