# The game as it is run: the verified player, the advisor, and apples placed by
# a random number generator. Both the window and the benchmark call `tick`.

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./advisor.bend as A

type Run is Data:
  Run{player: P.Player, seed: U32}

# a cell drawn uniformly from a list
def draw(seed: U32, +cells: List<&2, S.Cell>) -> S.Cell:
  Maybe.default(&2, S.Cell,
    List.get(&2, S.Cell, cells, U32.to_nat((seed % U32.max(1, U32.from_nat(List.length(&2, S.Cell, cells))) : U32))), B.corner())

def open.add(free: Bool, c: S.Cell, rest: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match free:
    case True{}:
      c <> rest
    case False{}:
      rest

# the free cells among columns 0 .. x-1 of row y, then rest
def open.row(x: Nat, +y: Nat, +snake: List<&2, S.Cell>, rest: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match x:
    case 0n:
      rest
    case 1n++p:
      open.add(S.absent(S.Cell{p, y}, snake), S.Cell{p, y}, open.row(p, y, snake, rest))

# the free cells among rows 0 .. y-1
def open(y: Nat, +w: Nat, +snake: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match y:
    case 0n:
      Nil{}
    case 1n++q:
      open.row(w, q, snake, open(q, w, snake))

def pick.if(near: Bool, seed: U32, w: Nat, h: Nat, snake: List<&2, S.Cell>) -> S.Cell:
  match near:
    case True{}:
      draw(seed, open(h, w, snake))
    case False{}:
      B.corner()

# Where the next apple goes if this move eats, which takes a head beside the
# apple. The snake is then on the apple too, so this draws from exactly the legal
# spawns, all equally likely.
def pick(seed: U32, w: Nat, h: Nat, s: P.Player) -> S.Cell:
  match s:
    case P.Player{S.Playing{+head, body, +apple}, route, patience}:
      pick.if(S.touch(head, apple), seed, w, h, apple <> head <> body)
    case _:
      B.corner()

# the advisor, or nobody: without hints the player just follows its first cycle
def hints(smart: Bool, seed: U32, s: P.Player) -> List<&2, P.Hint>:
  match smart:
    case True{}:
      A.advise(seed, 3000n, s)
    case False{}:
      Nil{}

def turn(w: Nat, h: Nat, smart: Bool, +seed: U32, +s: P.Player) -> P.Turn:
  P.Turn{hints(smart, seed, s), pick(A.random(seed), w, h, s)}

def next(seed: U32) -> U32:
  A.random(A.random(A.random(seed)))

# One frame of the game on a w x h board.
def tick(+w: Nat, +h: Nat, +k: Nat, +smart: Bool, r: Run) -> Run:
  Run{+player, +seed} = r
  Run{P.step(w, h, k, turn(w, h, smart, seed, player), player), next(seed)}

# a (2+a) x (2+2b) game from a seed
def begin(+a: Nat, +b: Nat, k: Nat, +seed: U32) -> Run:
  Run{B.start(a, b, k, draw(seed, B.zigzag(1n+a, 1n+b))), next(seed)}

def ticks(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, r: Run) -> Run:
  match n:
    case 0n:
      r
    case 1n+p:
      ticks(p, w, h, k, smart, tick(w, h, k, smart, r))

def game(r: Run) -> S.Game:
  Run{player, seed} = r
  P.game(player)
