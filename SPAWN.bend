# Where apples appear: always on a free cell, and nowhere only once the board
# is full.

import Base
import ./SPEC.bend as S
import ./KIT.bend as K

# an apple, if there is one, is on a free cell
def good(w: Nat, h: Nat, snake: List<&2, S.Cell>, m: Maybe<&2, S.Cell>) -> Bool:
  match m:
    case Some{a}:
      S.free(w, h, a, snake)
    case None{}:
      True{}

# if there is no m there is no n
def agree(m: Maybe<&2, S.Cell>, n: Maybe<&2, S.Cell>) -> Bool:
  match m:
    case Some{a}:
      True{}
    case None{}:
      Maybe.is_none(&2, S.Cell, n)

def or_good(hit: Bool, +w: Nat, +h: Nat, +snake: List<&2, S.Cell>, +c: S.Cell, -rest: Unit -> Maybe<&2, S.Cell>, e: {hit == S.absent(c, snake) : Bool},
  on: S.T(S.on_board(w, h, c)), r: S.T(good(w, h, snake, rest(Unit{})))) -> S.T(good(w, h, snake, S.first_free.or(c, rest, hit))):
  match hit:
    case True{}:
      K.and_i(S.on_board(w, h, c), S.absent(c, snake), on,
        (%e : S.T(_)
         Unit{}))
    case False{}:
      r

def then_good(a: Maybe<&2, S.Cell>, +w: Nat, +h: Nat, +snake: List<&2, S.Cell>, -rest: Unit -> Maybe<&2, S.Cell>, g: S.T(good(w, h, snake, a)),
  r: S.T(good(w, h, snake, rest(Unit{})))) -> S.T(good(w, h, snake, S.first_free.then(a, rest))):
  match a:
    case Some{c}:
      g
    case None{}:
      r

def row_good(x: Nat, +y: Nat, +w: Nat, +h: Nat, +snake: List<&2, S.Cell>, +lx: S.T(Nat.is_le(x, w)), +ly: S.T(Nat.is_lt(y, h)))
  -> S.T(good(w, h, snake, S.first_free.row(x, y, snake))):
  match x:
    case 0n:
      Unit{}
    case 1n++p:
      or_good(S.absent(S.Cell{p, y}, snake), w, h, snake, S.Cell{p, y}, u => S.first_free.row(p, y, snake), {==},
        K.and_i(Nat.is_lt(p, w), Nat.is_lt(y, h), K.le_lt(p, w, lx), ly),
        row_good(p, y, w, h, snake, K.le_down(p, w, lx), ly))

def first_good(y: Nat, +w: Nat, +h: Nat, +snake: List<&2, S.Cell>, +ly: S.T(Nat.is_le(y, h))) -> S.T(good(w, h, snake, S.first_free(y, w, snake))):
  match y:
    case 0n:
      Unit{}
    case 1n++q:
      then_good(S.first_free.row(w, q, snake), w, h, snake, u => S.first_free(q, w, snake),
        row_good(w, q, w, h, snake, K.le_refl(w), K.le_lt(q, h, ly)),
        first_good(q, w, h, snake, K.le_down(q, h, ly)))

def spawn_good.if(ok: Bool, +w: Nat, +h: Nat, +pick: S.Cell, +snake: List<&2, S.Cell>, e: {ok == S.free(w, h, pick, snake) : Bool})
  -> S.T(good(w, h, snake, S.spawn.if(w, h, pick, snake, ok))):
  match ok:
    case True{}:
      %e : S.T(_)
      Unit{}
    case False{}:
      first_good(h, w, h, snake, K.le_refl(h))

def spawn_good(+w: Nat, +h: Nat, +pick: S.Cell, +snake: List<&2, S.Cell>) -> S.T(good(w, h, snake, S.spawn(w, h, pick, snake))):
  spawn_good.if(S.free(w, h, pick, snake), w, h, pick, snake, {==})

def agree_self(m: Maybe<&2, S.Cell>) -> S.T(agree(m, m)):
  match m:
    case Some{a}:
      Unit{}
    case None{}:
      Unit{}

def spawn_agree.if(ok: Bool, +w: Nat, +h: Nat, +pick: S.Cell, +snake: List<&2, S.Cell>) -> S.T(agree(S.spawn.if(w, h, pick, snake, ok), S.first_free(h, w, snake))):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      agree_self(S.first_free(h, w, snake))

def spawn_agree(+w: Nat, +h: Nat, +pick: S.Cell, +snake: List<&2, S.Cell>) -> S.T(agree(S.spawn(w, h, pick, snake), S.first_free(h, w, snake))):
  spawn_agree.if(S.free(w, h, pick, snake), w, h, pick, snake)

# A board with no free cell is full
# ---------------------------------

def none(m: Maybe<&2, S.Cell>) -> Bool:
  Maybe.is_none(&2, S.Cell, m)

def or_none_l(hit: Bool, -c: S.Cell, -rest: Unit -> Maybe<&2, S.Cell>, n: S.T(none(S.first_free.or(c, rest, hit)))) -> S.T(Bool.not(hit)):
  match hit:
    case True{}:
      n
    case False{}:
      Unit{}

def or_none_r(hit: Bool, -c: S.Cell, -rest: Unit -> Maybe<&2, S.Cell>, n: S.T(none(S.first_free.or(c, rest, hit)))) -> S.T(none(rest(Unit{}))):
  match hit:
    case True{}:
      Empty.absurd(S.T(none(rest(Unit{}))), n)
    case False{}:
      n

def then_none_l(a: Maybe<&2, S.Cell>, -rest: Unit -> Maybe<&2, S.Cell>, n: S.T(none(S.first_free.then(a, rest)))) -> S.T(none(a)):
  match a:
    case Some{c}:
      n
    case None{}:
      Unit{}

def then_none_r(a: Maybe<&2, S.Cell>, -rest: Unit -> Maybe<&2, S.Cell>, n: S.T(none(S.first_free.then(a, rest)))) -> S.T(none(rest(Unit{}))):
  match a:
    case Some{c}:
      Empty.absurd(S.T(none(rest(Unit{}))), n)
    case None{}:
      n

def row_full.pick(-x: Nat, -p: Nat, -y: Nat, -snake: List<&2, S.Cell>, o: Or({x == p : Nat}, S.T(Nat.is_lt(x, p))),
  now: S.T(Bool.not(S.absent(S.Cell{p, y}, snake))), later: S.T(Nat.is_lt(x, p)) -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake)))) -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake))):
  match o:
    case Inl{e}:
      %K.sym(Nat, x, p, e) : S.T(Bool.not(S.absent(S.Cell{_, y}, snake)))
      now
    case Inr{u}:
      later(u)

def row_full(w: Nat, +x: Nat, +y: Nat, +snake: List<&2, S.Cell>, +n: S.T(none(S.first_free.row(w, y, snake))), lx: S.T(Nat.is_lt(x, w)))
  -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake))):
  match w:
    case 0n:
      Empty.absurd(S.T(Bool.not(S.absent(S.Cell{x, y}, snake))), K.not_lt_zero(x, lx))
    case 1n++p:
      row_full.pick(x, p, y, snake, K.lt_split(x, p, lx),
        or_none_l(S.absent(S.Cell{p, y}, snake), S.Cell{p, y}, u => S.first_free.row(p, y, snake), n),
        u => row_full(p, x, y, snake, or_none_r(S.absent(S.Cell{p, y}, snake), S.Cell{p, y}, v => S.first_free.row(p, y, snake), n), u))

def full.pick(-y: Nat, +q: Nat, +x: Nat, +w: Nat, +snake: List<&2, S.Cell>, o: Or({y == q : Nat}, S.T(Nat.is_lt(y, q))), lx: S.T(Nat.is_lt(x, w)),
  now: S.T(none(S.first_free.row(w, q, snake))), later: S.T(Nat.is_lt(y, q)) -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake)))) -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake))):
  match o:
    case Inl{e}:
      %K.sym(Nat, y, q, e) : S.T(Bool.not(S.absent(S.Cell{x, _}, snake)))
      row_full(w, x, q, snake, now, lx)
    case Inr{u}:
      later(u)

def full(h: Nat, +w: Nat, +x: Nat, +y: Nat, +snake: List<&2, S.Cell>, +n: S.T(none(S.first_free(h, w, snake))), +lx: S.T(Nat.is_lt(x, w)), ly: S.T(Nat.is_lt(y, h)))
  -> S.T(Bool.not(S.absent(S.Cell{x, y}, snake))):
  match h:
    case 0n:
      Empty.absurd(S.T(Bool.not(S.absent(S.Cell{x, y}, snake))), K.not_lt_zero(y, ly))
    case 1n++q:
      full.pick(y, q, x, w, snake, K.lt_split(y, q, ly), lx, then_none_l(S.first_free.row(w, q, snake), u => S.first_free(q, w, snake), n),
        u => full(q, w, x, y, snake, then_none_r(S.first_free.row(w, q, snake), v => S.first_free(q, w, snake), n), lx, u))

def not_and(a: Bool, -b: Bool, f: S.T(a) -> S.T(Bool.not(b))) -> S.T(Bool.not(a && b)):
  match a:
    case True{}:
      f(Unit{})
    case False{}:
      Unit{}

def none_free(+w: Nat, +h: Nat, c: S.Cell, +snake: List<&2, S.Cell>, n: S.T(none(S.first_free(h, w, snake)))) -> S.T(Bool.not(S.free(w, h, c, snake))):
  match c:
    case S.Cell{+x, +y}:
      not_and(S.on_board(w, h, S.Cell{x, y}), S.absent(S.Cell{x, y}, snake),
        +on => full(h, w, x, y, snake, n, K.and_l(Nat.is_lt(x, w), Nat.is_lt(y, h), on), K.and_r(Nat.is_lt(x, w), Nat.is_lt(y, h), on)))
