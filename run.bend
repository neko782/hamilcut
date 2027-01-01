# The game as it is run: the verified player, the advisor, and apples placed by
# a random number generator. Both the window and the benchmark call `tick`.

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./advisor.bend as A

type Run is Data:
  Run{player: P.Player, seed: U32}

# a cell drawn uniformly from the free ones, which are the plan's
def draw(seed: U32, +plan: List<&2, S.Cell>) -> S.Cell:
  Maybe.default(&2, S.Cell,
    List.get(&2, S.Cell, plan, U32.to_nat((seed % U32.max(1, U32.from_nat(List.length(&2, S.Cell, plan))) : U32))), B.corner())

def skip.if(hit: Bool, c: S.Cell, t: List<&2, S.Cell>, r: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match hit:
    case True{}:
      t
    case False{}:
      c <> r

# xs without c
def skip(xs: List<&2, S.Cell>, +c: S.Cell) -> List<&2, S.Cell>:
  match xs:
    case Nil{}:
      Nil{}
    case +x <> +t:
      skip.if(S.same(x, c), x, t, skip(t, c))

# After a move that eats, the free cells are those of the plan now, without the
# apple. So this draws from exactly the legal spawns, all equally likely.
def pick(seed: U32, s: P.Player) -> S.Cell:
  match s:
    case P.Player{S.Playing{head, body, apple}, plan, patience}:
      draw(seed, skip(plan, apple))
    case _:
      B.corner()

# the advisor, or nobody: without hints the player just follows its cycle
def hints(smart: Bool, seed: U32, s: P.Player) -> List<&2, P.Hint>:
  match smart:
    case True{}:
      A.advise(seed, 3000n, s)
    case False{}:
      Nil{}

def turn(smart: Bool, +seed: U32, +s: P.Player) -> P.Turn:
  P.Turn{hints(smart, seed, s), pick(A.random(seed), s)}

def next(seed: U32) -> U32:
  A.random(A.random(A.random(seed)))

# One frame of the game on a w x h board.
def tick(+w: Nat, +h: Nat, +k: Nat, +smart: Bool, r: Run) -> Run:
  Run{+player, +seed} = r
  Run{P.step(w, h, k, turn(smart, seed, player), player), next(seed)}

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
