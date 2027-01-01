# Why the game ends: a count of moves that every step lowers.

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./KIT.bend as K
import ./SPAWN.bend as A
import ./STEP.bend as Q

# how many cells of the plan come before a
def index.if(hit: Bool, n: Nat) -> Nat:
  match hit:
    case True{}:
      0n
    case False{}:
      1n+n

def index(xs: List<&2, S.Cell>, +a: S.Cell) -> Nat:
  match xs:
    case Nil{}:
      0n
    case +x <> t:
      index.if(S.same(x, a), index(t, a))

def len(xs: List<&2, S.Cell>) -> Nat:
  List.length(&2, S.Cell, xs)

# moves along the route before the one that eats a
def left(route: P.Route, +a: S.Cell) -> Nat:
  match route:
    case P.Cycle{loop}:
      index(loop, a)
    case P.Walk{next, rest, loop}:
      len(rest)

# Moves before this apple is eaten, at most. lap bounds the moves along any
# route: it is the number of cells of the board.
def budget(lap: Nat, patience: Nat, apple: S.Cell, route: P.Route) -> Nat:
  match patience:
    case 0n:
      1n+left(route, apple)
    case 1n+p:
      1n+Nat.add(p, lap)

# moves before the game is won, at most; bar bounds the later apples
def need(lap: Nat, bar: Nat, s: P.Player) -> Nat:
  P.Player{game, +route, patience} = s
  match game:
    case S.Playing{head, body, apple}:
      Nat.add(budget(lap, patience, apple, route), Nat.mul(P.pred(P.spare(route)), bar))
    case S.Won{x}:
      0n
    case S.Dead{}:
      0n

# index
# -----

def index_lt.if(hit: Bool, -a: S.Cell, +t: List<&2, S.Cell>, -n: Nat, i: S.T(Nat.is_eq(P.bump(hit, P.count(a, t)), 1n)),
  r: S.T(Nat.is_eq(P.count(a, t), 1n)) -> S.T(Nat.is_le(1n+n, len(t)))) -> S.T(Nat.is_le(index.if(hit, n), len(t))):
  match hit:
    case True{}:
      K.le_zero(len(t))
    case False{}:
      r(i)

def index_lt(xs: List<&2, S.Cell>, +a: S.Cell, i: S.T(Nat.is_eq(P.count(a, xs), 1n))) -> S.T(Nat.is_le(1n+index(xs, a), len(xs))):
  match xs:
    case Nil{}:
      i
    case +x <> +t:
      index_lt.if(S.same(x, a), a, t, index(t, a), i, j => index_lt(t, a, j))

def index_snoc.if(hit: Bool, -a: S.Cell, -t: List<&2, S.Cell>, -n: Nat, -m: Nat, i: S.T(Nat.is_eq(P.bump(hit, P.count(a, t)), 1n)),
  r: S.T(Nat.is_eq(P.count(a, t), 1n)) -> {n == m : Nat}) -> {index.if(hit, n) == index.if(hit, m) : Nat}:
  match hit:
    case True{}:
      {==}
    case False{}:
      %r(i) : {1n+n == 1n+_ : Nat}
      {==}

def index_snoc(xs: List<&2, S.Cell>, +a: S.Cell, +tip: S.Cell, i: S.T(Nat.is_eq(P.count(a, xs), 1n))) -> {index(xs, a) == index(List.append(&2, S.Cell, xs, [tip]), a) : Nat}:
  match xs:
    case Nil{}:
      Empty.absurd({0n == index([tip], a) : Nat}, i)
    case +x <> +t:
      index_snoc.if(S.same(x, a), a, t, index(t, a), index(List.append(&2, S.Cell, t, [tip]), a), i, j => index_snoc(t, a, tip, j))

# A certified route is short, and is not empty
# ------------------------------------------

def left_lt(route: P.Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell,
  v: S.T(P.valid(w, h, head, body, apple, route)), f: S.T(S.free(w, h, apple, head <> body)), l: S.T(P.small(Nat.mul(h, w), route)))
  -> S.T(Nat.is_le(1n+left(route, apple), Nat.mul(h, w))):
  match route:
    case P.Cycle{+loop}:
      K.le_trans(1n+index(loop, apple), len(loop), Nat.mul(h, w), index_lt(loop, apple, Q.in_plan(w, h, head, body, apple, loop, v, f)), l)
    case P.Walk{next, +rest, +loop}:
      K.and_l(Nat.is_le(1n+len(rest), Nat.mul(h, w)), Nat.is_le(len(loop), Nat.mul(h, w)), l)

def spare_pos(route: P.Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell,
  v: S.T(P.valid(w, h, head, body, apple, route)), f: S.T(S.free(w, h, apple, head <> body))) -> S.T(Nat.is_le(1n, P.spare(route))):
  match route:
    case P.Cycle{+loop}:
      K.le_trans(1n, 1n+index(loop, apple), len(loop), K.le_zero(index(loop, apple)), index_lt(loop, apple, Q.in_plan(w, h, head, body, apple, loop, v, f)))
    case P.Walk{next, rest, +loop}:
      K.le_zero(len(loop))

# A move that does not eat lowers the budget
# ------------------------------------------

def less(+apple: S.Cell, route: P.Route, hint: P.Hint) -> Bool:
  P.Hint{to, next} = hint
  S.same(to, apple) || Nat.is_le(2n+left(next, apple), 1n+left(route, apple))

def less_follow.if(hit: Bool, +apple: S.Cell, +t: List<&2, S.Cell>, +tip: S.Cell, +i: S.T(Nat.is_eq(P.bump(hit, P.count(apple, t)), 1n)))
  -> S.T(hit || Nat.is_le(2n+index(P.advance(hit, t, tip), apple), 1n+index.if(hit, index(t, apple)))):
  match hit:
    case True{}:
      Unit{}
    case False{}:
      %index_snoc(t, apple, tip, i) : S.T(Nat.is_le(_, index(t, apple)))
      K.le_refl(index(t, apple))

def less_follow(route: P.Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell,
  v: S.T(P.valid(w, h, head, body, apple, route)), f: S.T(S.free(w, h, apple, head <> body)))
  -> S.T(less(apple, route, P.follow(head, body, apple, route))):
  match route:
    case P.Cycle{Nil{}}:
      Empty.absurd(S.T(less(apple, P.Cycle{Nil{}}, P.Hint{head, P.Cycle{Nil{}}})), Q.in_plan(w, h, head, body, apple, Nil{}, v, f))
    case P.Cycle{+n <> +t}:
      less_follow.if(S.same(n, apple), apple, t, P.last(body, head), Q.in_plan(w, h, head, body, apple, n <> t, v, f))
    case P.Walk{+x, Nil{}, +loop}:
      K.or_l(S.same(x, apple), Nat.is_le(2n+index(loop, apple), 1n),
        K.and_l(S.same(x, apple), S.legal(w, h, head, x, head <> body) && P.cert(w, h, x, head <> body, loop), v))
    case P.Walk{+x, +y <> +t, loop}:
      K.or_r(S.same(x, apple), Nat.is_le(len(t), len(t)), K.le_refl(len(t)))

# a fresh apple costs at most one bar, and so does any other
def budget_bar(k: Nat, +lap: Nat, +apple: S.Cell, +route: P.Route, l: S.T(Nat.is_le(1n+left(route, apple), lap)))
  -> S.T(Nat.is_le(budget(lap, k, apple, route), Nat.add(k, lap))):
  match k:
    case 0n:
      l
    case 1n+p:
      K.le_refl(Nat.add(p, lap))

# budgets are never zero
def budget_pos(patience: Nat, +lap: Nat, +apple: S.Cell, +route: P.Route, +y: Nat) -> S.T(Nat.is_le(1n+y, Nat.add(budget(lap, patience, apple, route), y))):
  match patience:
    case 0n:
      K.le_add_l(left(route, apple), y)
    case 1n+p:
      K.le_add_l(Nat.add(p, lap), y)
