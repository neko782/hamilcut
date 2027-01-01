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

# moves before this apple is eaten, at most
def budget(patience: Nat, apple: S.Cell, plan: List<&2, S.Cell>) -> Nat:
  match patience:
    case 0n:
      1n+index(plan, apple)
    case 1n+p:
      1n+Nat.add(p, len(plan))

# moves before the game is won, at most; bar bounds the later apples
def need(bar: Nat, s: P.Player) -> Nat:
  P.Player{game, +plan, patience} = s
  match game:
    case S.Playing{head, body, apple}:
      Nat.add(budget(patience, apple, plan), Nat.mul(S.pred(len(plan)), bar))
    case S.Won{x}:
      0n
    case S.Dead{}:
      0n

# index
# -----

def index_lt.if(hit: Bool, -a: S.Cell, +t: List<&2, S.Cell>, -n: Nat, i: S.T(Nat.is_eq(S.bump(hit, S.count(a, t)), 1n)),
  r: S.T(Nat.is_eq(S.count(a, t), 1n)) -> S.T(Nat.is_le(1n+n, len(t)))) -> S.T(Nat.is_le(index.if(hit, n), len(t))):
  match hit:
    case True{}:
      K.le_zero(len(t))
    case False{}:
      r(i)

def index_lt(xs: List<&2, S.Cell>, +a: S.Cell, i: S.T(Nat.is_eq(S.count(a, xs), 1n))) -> S.T(Nat.is_le(1n+index(xs, a), len(xs))):
  match xs:
    case Nil{}:
      i
    case +x <> +t:
      index_lt.if(S.same(x, a), a, t, index(t, a), i, j => index_lt(t, a, j))

def index_snoc.if(hit: Bool, -a: S.Cell, -t: List<&2, S.Cell>, -n: Nat, -m: Nat, i: S.T(Nat.is_eq(S.bump(hit, S.count(a, t)), 1n)),
  r: S.T(Nat.is_eq(S.count(a, t), 1n)) -> {n == m : Nat}) -> {index.if(hit, n) == index.if(hit, m) : Nat}:
  match hit:
    case True{}:
      {==}
    case False{}:
      %r(i) : {1n+n == 1n+_ : Nat}
      {==}

def index_snoc(xs: List<&2, S.Cell>, +a: S.Cell, +tip: S.Cell, i: S.T(Nat.is_eq(S.count(a, xs), 1n))) -> {index(xs, a) == index(List.append(&2, S.Cell, xs, [tip]), a) : Nat}:
  match xs:
    case Nil{}:
      Empty.absurd({0n == index([tip], a) : Nat}, i)
    case +x <> +t:
      index_snoc.if(S.same(x, a), a, t, index(t, a), index(List.append(&2, S.Cell, t, [tip]), a), i, j => index_snoc(t, a, tip, j))

# A move that does not eat lowers the budget
# ------------------------------------------

def less(+apple: S.Cell, plan: List<&2, S.Cell>, hint: P.Hint) -> Bool:
  P.Hint{to, next} = hint
  S.same(to, apple) || Nat.is_le(1n+budget(0n, apple, next), budget(0n, apple, plan))

def less_follow.if(hit: Bool, +apple: S.Cell, +t: List<&2, S.Cell>, +tip: S.Cell, +i: S.T(Nat.is_eq(S.bump(hit, S.count(apple, t)), 1n)))
  -> S.T(hit || Nat.is_le(2n+index(P.advance(hit, t, tip), apple), 1n+index.if(hit, index(t, apple)))):
  match hit:
    case True{}:
      Unit{}
    case False{}:
      %index_snoc(t, apple, tip, i) : S.T(Nat.is_le(_, index(t, apple)))
      K.le_refl(index(t, apple))

def less_follow(plan: List<&2, S.Cell>, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, i: S.T(Nat.is_eq(S.count(apple, plan), 1n)))
  -> S.T(less(apple, plan, P.follow(head, body, apple, plan))):
  match plan:
    case Nil{}:
      Empty.absurd(S.T(less(apple, Nil{}, P.Hint{head, Nil{}})), i)
    case +n <> +t:
      less_follow.if(S.same(n, apple), apple, t, P.last(body, head), i)

# the budget after a move that does not eat, when advice was allowed
def free_less(p: Nat, +apple: S.Cell, +next: List<&2, S.Cell>, i: S.T(Nat.is_eq(S.count(apple, next), 1n)))
  -> S.T(Nat.is_le(budget(p, apple, next), Nat.add(p, len(next)))):
  match p:
    case 0n:
      index_lt(next, apple, i)
    case 1n+q:
      K.le_refl(Nat.add(q, len(next)))

# a fresh apple costs at most one bar
def budget_bar(k: Nat, +apple: S.Cell, +plan: List<&2, S.Cell>, +n: Nat, i: S.T(Nat.is_eq(S.count(apple, plan), 1n)), +l: S.T(Nat.is_le(len(plan), n)))
  -> S.T(Nat.is_le(budget(k, apple, plan), Nat.add(k, n))):
  match k:
    case 0n:
      K.le_trans(1n+index(plan, apple), len(plan), n, index_lt(plan, apple, i), l)
    case 1n+p:
      K.le_add2(p, len(plan), n, l)

# budgets are never zero
def budget_pos(patience: Nat, +apple: S.Cell, +plan: List<&2, S.Cell>, +y: Nat) -> S.T(Nat.is_le(1n+y, Nat.add(budget(patience, apple, plan), y))):
  match patience:
    case 0n:
      K.le_add_l(index(plan, apple), y)
    case 1n+p:
      K.le_add_l(Nat.add(p, len(plan)), y)
