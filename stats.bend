# Is it boring? Plays whole games with the advisor and without it, which is
# plain cycle following, on the same seeds, and compares them.
#
#   bend stats.bend -o stats && ./stats [columns rows log2-games]

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./run.bend as R

# sums over moves and games. left: moves that did not go where the certificate
# of the move before would have gone. reshaped: moves that changed it at all.
# forced: moves out of patience. worst: most moves for one apple. eighths:
# moves while the snake filled the first, second, .. eighth of the board.
type Stats is Data:
  Stats{won: U32, moves: U32, left: U32, reshaped: U32, forced: U32, worst: U32, eighths: List<&2, U32>}

def zeros() -> List<&2, U32>:
  [0, 0, 0, 0, 0, 0, 0, 0]

def add_all(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  match xs ys:
    case x <> s y <> t:
      (x + y : U32) <> add_all(s, t)
    case _ _:
      Nil{}

def plus(a: Stats, b: Stats) -> Stats:
  Stats{a1, a2, a3, a4, a5, a6, a7} = a
  Stats{b1, b2, b3, b4, b5, b6, b7} = b
  Stats{(a1 + b1 : U32), (a2 + b2 : U32), (a3 + b3 : U32), (a4 + b4 : U32), (a5 + b5 : U32), U32.max(a6, b6), add_all(a7, b7)}

def bump_at(xs: List<&2, U32>, n: Nat) -> List<&2, U32>:
  match xs n:
    case Nil{} _:
      Nil{}
    case x <> t 0n:
      (x + 1 : U32) <> t
    case x <> t 1n+p:
      x <> bump_at(t, p)

def equal(xs: List<&2, S.Cell>, ys: List<&2, S.Cell>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> s y <> t:
      S.same(x, y) && equal(s, t)
    case _ _:
      False{}

def same_route(a: P.Route, b: P.Route) -> Bool:
  match a b:
    case P.Cycle{x} P.Cycle{y}:
      equal(x, y)
    case P.Walk{a1, a2, a3} P.Walk{b1, b2, b3}:
      S.same(a1, b1) && (equal(a2, b2) && equal(a3, b3))
    case _ _:
      False{}

def head_is(x: S.Cell, g: S.Game) -> Bool:
  match g:
    case S.Playing{head, body, apple}:
      S.same(x, head)
    case S.Won{head <> body}:
      S.same(x, head)
    case _:
      False{}

def route_of(s: P.Player) -> P.Route:
  P.Player{game, route, patience} = s
  route

def to_of(h: P.Hint) -> S.Cell:
  P.Hint{to, route} = h
  to

def followed(h: P.Hint) -> P.Route:
  P.Hint{to, route} = h
  route

def playing(g: S.Game) -> Bool:
  match g:
    case S.Playing{head, body, apple}:
      True{}
    case _:
      False{}

def victory(g: S.Game) -> Bool:
  match g:
    case S.Won{x}:
      True{}
    case _:
      False{}

def note(+area: U32, before: P.Player, +after: P.Player, +since: U32, st: Stats) -> Stats:
  match before:
    case P.Player{S.Playing{+head, +body, +apple}, +route, +patience}:
      Stats{won, moves, left, reshaped, forced, worst, eighths} = st
      +next = P.follow(head, body, apple, route)
      +to = head_is(to_of(next), P.game(after))
      +same = same_route(followed(next), route_of(after))
      Stats{(won + Bool.to_u32(victory(P.game(after))) : U32), (moves + 1 : U32), (left + Bool.to_u32(Bool.not(to)) : U32),
        (reshaped + Bool.to_u32(Bool.not(to && same)) : U32), (forced + Bool.to_u32(Nat.is_eq(patience, 0n)) : U32),
        U32.max(worst, since), bump_at(eighths, U32.to_nat((U32.from_nat(List.length(&2, S.Cell, body)) * 8 / (area - 1) : U32)))}
    case _:
      st

def player(r: R.Run) -> P.Player:
  R.Run{p, seed} = r
  p

# cells the snake covers; 0 once dead
def size(g: S.Game) -> Nat:
  match g:
    case S.Playing{head, body, apple}:
      1n+List.length(&2, S.Cell, body)
    case S.Won{s}:
      List.length(&2, S.Cell, s)
    case S.Dead{}:
      0n

def length(r: R.Run) -> Nat:
  size(R.game(r))

def since_next(same: Bool, n: U32) -> U32:
  match same:
    case True{}:
      (n + 1 : U32)
    case False{}:
      1

def go.on(more: Bool, st: Stats, rest: Stats -> Stats) -> Stats:
  match more:
    case True{}:
      rest(st)
    case False{}:
      st

# plays until the game is over; since counts moves for the current apple
def go(n: Nat, +w: Nat, +h: Nat, +k: Nat, +smart: Bool, +r: R.Run, +since: U32, st: Stats) -> Stats:
  match n:
    case 0n:
      st
    case 1n+p:
      +r2 = R.tick(w, h, k, smart, r)
      go.on(playing(R.game(r)), note(U32.from_nat(Nat.mul(w, h)), player(r), player(r2), since, st),
        s => go(p, w, h, k, smart, r2, since_next(Nat.is_eq(length(r), length(r2)), since), s))

def one(+a: Nat, +b: Nat, +smart: Bool, seed: U32) -> Stats:
  +w = B.width(a)
  +h = B.height(b)
  +k = Nat.mul(w, h)
  go(1000000n, w, h, k, smart, R.begin(a, b, k, seed), 1, Stats{0, 0, 0, 0, 0, 0, zeros()})

def many(d: Nat, +a: Nat, +b: Nat, +smart: Bool, +seed: U32) -> Stats:
  match d:
    case 0n:
      one(a, b, smart, (seed * 2654435761 : U32))
    case 1n++p:
      x y = many(p, a, b, smart, (seed * 2 : U32)) many(p, a, b, smart, (seed * 2 + 1 : U32))
      plus(x, y)

def tenths(+n: U32) -> String:
  U32.show((n / 10 : U32)) ++ "." ++ U32.show((n % 10 : U32))

def percent(a: U32, b: U32) -> String:
  tenths((a * 1000 / b : U32)) ++ "%"

# moves per apple in each eighth
def per(xs: List<&2, U32>, +apples: U32) -> String:
  match xs:
    case Nil{}:
      ""
    case x <> t:
      tenths((x * 80 / apples : U32)) ++ "  " ++ per(t, apples)

def report(name: String, +games: U32, +apples: U32, s: Stats) -> String:
  Stats{won, +moves, left, reshaped, forced, worst, eighths} = s
  name ++ "\n  games won            " ++ U32.show(won) ++ " of " ++ U32.show(games)
    ++ "\n  moves per game       " ++ U32.show((moves / games : U32))
    ++ "\n  moves per apple      " ++ tenths((moves * 10 / apples : U32))
    ++ "\n    by eighth filled   " ++ per(eighths, apples)
    ++ "\n  worst single apple   " ++ U32.show(worst)
    ++ "\n  left the certificate " ++ percent(left, moves) ++ " of moves"
    ++ "\n  reshaped it          " ++ percent(reshaped, moves) ++ " of moves"
    ++ "\n  fallback moves       " ++ U32.show(forced)

# the numbers on the command line, without the program's name
def numbers(xs: List<String>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> t:
      Maybe.default(&2, Nat, Nat.read(x), 0n) <> numbers(t)

def compare(+w: Nat, +h: Nat, +d: Nat) -> IO(Unit):
  +a = Nat.sub(w, 2n)
  +b = Nat.sub(Nat.div(h, 2n), 1n)
  +games = U32.shln(1, d)
  +apples = (games * (U32.from_nat(Nat.mul(2n+a, Nat.double(1n+b))) - 1) : U32)
  do IO<Unit>:
    IO.print(Nat.show(2n+a) ++ " x " ++ Nat.show(Nat.double(1n+b)) ++ " board")
    IO.print(report("plain cycle following", games, apples, many(d, a, b, False{}, 1)))
    IO.print(report("with the advisor", games, apples, many(d, a, b, True{}, 1)))

def read_args(xs: List<&2, Nat>) -> IO(Unit):
  match xs:
    case _ <> w <> h <> d <> _:
      compare(w, h, d)
    case _:
      compare(16n, 16n, 4n)

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), xs => read_args(numbers(xs)))
