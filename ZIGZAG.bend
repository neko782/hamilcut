# The opening plan of board.bend is a Hamiltonian cycle on every board with
# 1+v columns (v >= 1) and 2r rows (r >= 1).

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./KIT.bend as K
import ./STEP.bend as Q

# Neighbours
# ----------

def touch_x(+x: Nat, +y: Nat) -> S.T(S.touch(S.Cell{x, y}, S.Cell{1n+x, y})):
  %K.or_comm(Nat.is_eq(y, y) && S.near(x, 1n+x), Nat.is_eq(x, 1n+x) && S.near(y, y)) : S.T(_)
  %K.yes(Nat.is_eq(y, y), K.eq_refl(y)) : S.T((_ && S.near(x, 1n+x)) || (Nat.is_eq(x, 1n+x) && S.near(y, y)))
  %K.yes(Nat.is_eq(x, x), K.eq_refl(x)) : S.T((_ || Nat.is_eq(x, 2n+x)) || (Nat.is_eq(x, 1n+x) && S.near(y, y)))
  Unit{}

def touch_y(+x: Nat, +y: Nat) -> S.T(S.touch(S.Cell{x, y}, S.Cell{x, 1n+y})):
  %K.yes(Nat.is_eq(x, x), K.eq_refl(x)) : S.T((_ && S.near(y, 1n+y)) || (Nat.is_eq(y, 1n+y) && S.near(x, x)))
  %K.yes(Nat.is_eq(y, y), K.eq_refl(y)) : S.T((_ || Nat.is_eq(y, 2n+y)) || (Nat.is_eq(y, 1n+y) && S.near(x, x)))
  Unit{}

# The cycle is connected
# ----------------------

def right_chain(u: Nat, +y: Nat, +rest: List<&2, S.Cell>, +s: S.Cell, +e: S.Cell, t: S.T(S.touch(s, S.Cell{1n, y})), c: S.T(P.chain(rest, S.Cell{1n+u, y}, e)))
  -> S.T(P.chain(B.right(1n+u, y, rest), s, e)):
  match u:
    case 0n:
      K.and_i(S.touch(s, S.Cell{1n, y}), P.chain(rest, S.Cell{1n, y}, e), t, c)
    case 1n++p:
      right_chain(p, y, S.Cell{2n+p, y} <> rest, s, e, t,
        K.and_i(S.touch(S.Cell{1n+p, y}, S.Cell{2n+p, y}), P.chain(rest, S.Cell{2n+p, y}, e), touch_x(1n+p, y), c))

def left_chain(u: Nat, +y: Nat, +rest: List<&2, S.Cell>, +s: S.Cell, +e: S.Cell, t: S.T(S.touch(s, S.Cell{1n+u, y})), c: S.T(P.chain(rest, S.Cell{1n, y}, e)))
  -> S.T(P.chain(B.left(1n+u, y, rest), s, e)):
  match u:
    case 0n:
      K.and_i(S.touch(s, S.Cell{1n, y}), P.chain(rest, S.Cell{1n, y}, e), t, c)
    case 1n++p:
      K.and_i(S.touch(s, S.Cell{2n+p, y}), P.chain(B.left(1n+p, y, rest), S.Cell{2n+p, y}, e), t,
        left_chain(p, y, rest, S.Cell{2n+p, y}, e, K.touch_sym(S.Cell{1n+p, y}, S.Cell{2n+p, y}, touch_x(1n+p, y)), c))

# from any cell touching (1, 2r-1), or (0,0) when r is 0
def sweep_end(r: Nat, s: S.Cell) -> Type:
  match r:
    case 0n:
      S.T(S.touch(s, B.corner()))
    case 1n+q:
      S.T(S.touch(s, S.Cell{1n, 1n+Nat.double(q)}))

def below(q: Nat) -> sweep_end(q, S.Cell{1n, Nat.double(q)}):
  match q:
    case 0n:
      Unit{}
    case 1n++p:
      K.touch_sym(S.Cell{1n, 1n+Nat.double(p)}, S.Cell{1n, 2n+Nat.double(p)}, touch_y(1n, 1n+Nat.double(p)))

def sweep_chain(r: Nat, +u: Nat, +s: S.Cell, t: sweep_end(r, s)) -> S.T(P.chain(B.sweep(r, 1n+u), s, B.corner())):
  match r:
    case 0n:
      t
    case 1n++q:
      right_chain(u, 1n+Nat.double(q), B.left(1n+u, Nat.double(q), B.sweep(q, 1n+u)), s, B.corner(), t,
        left_chain(u, Nat.double(q), B.sweep(q, 1n+u), S.Cell{1n+u, 1n+Nat.double(q)}, B.corner(),
          K.touch_sym(S.Cell{1n+u, Nat.double(q)}, S.Cell{1n+u, 1n+Nat.double(q)}, touch_y(1n+u, Nat.double(q))),
          sweep_chain(q, u, S.Cell{1n, Nat.double(q)}, below(q))))

def down_chain(n: Nat, +rest: List<&2, S.Cell>, c: S.T(P.chain(rest, S.Cell{0n, n}, B.corner()))) -> S.T(P.chain(B.down(n, rest), B.corner(), B.corner())):
  match n:
    case 0n:
      c
    case 1n++p:
      down_chain(p, S.Cell{0n, 1n+p} <> rest, K.and_i(S.touch(S.Cell{0n, p}, S.Cell{0n, 1n+p}), P.chain(rest, S.Cell{0n, 1n+p}, B.corner()), touch_y(0n, p), c))

# It stays on the board
# ---------------------

def cell_on(+w: Nat, +h: Nat, +x: Nat, +y: Nat, lx: S.T(Nat.is_le(1n+x, w)), ly: S.T(Nat.is_le(1n+y, h))) -> S.T(S.on_board(w, h, S.Cell{x, y})):
  K.and_i(Nat.is_lt(x, w), Nat.is_lt(y, h), K.le_lt(x, w, lx), K.le_lt(y, h, ly))

def right_on(v: Nat, +w: Nat, +h: Nat, +y: Nat, +rest: List<&2, S.Cell>, +lx: S.T(Nat.is_le(1n+v, w)), +ly: S.T(Nat.is_le(1n+y, h)), o: S.T(P.all_on(w, h, rest)))
  -> S.T(P.all_on(w, h, B.right(v, y, rest))):
  match v:
    case 0n:
      o
    case 1n++p:
      right_on(p, w, h, y, S.Cell{1n+p, y} <> rest, K.le_down(1n+p, w, lx), ly,
        K.and_i(S.on_board(w, h, S.Cell{1n+p, y}), P.all_on(w, h, rest), cell_on(w, h, 1n+p, y, lx, ly), o))

def left_on(v: Nat, +w: Nat, +h: Nat, +y: Nat, +rest: List<&2, S.Cell>, +lx: S.T(Nat.is_le(1n+v, w)), +ly: S.T(Nat.is_le(1n+y, h)), o: S.T(P.all_on(w, h, rest)))
  -> S.T(P.all_on(w, h, B.left(v, y, rest))):
  match v:
    case 0n:
      o
    case 1n++p:
      K.and_i(S.on_board(w, h, S.Cell{1n+p, y}), P.all_on(w, h, B.left(p, y, rest)), cell_on(w, h, 1n+p, y, lx, ly),
        left_on(p, w, h, y, rest, K.le_down(1n+p, w, lx), ly, o))

def sweep_on(r: Nat, +v: Nat, +h: Nat, +l: S.T(Nat.is_le(Nat.double(r), h))) -> S.T(P.all_on(1n+v, h, B.sweep(r, v))):
  match r:
    case 0n:
      Unit{}
    case 1n++q:
      +l1 = K.le_down(1n+Nat.double(q), h, l)
      right_on(v, 1n+v, h, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v)), K.le_refl(v), l,
        left_on(v, 1n+v, h, Nat.double(q), B.sweep(q, v), K.le_refl(v), l1,
          sweep_on(q, v, h, K.le_down(Nat.double(q), h, l1))))

def down_on(n: Nat, +v: Nat, +h: Nat, +rest: List<&2, S.Cell>, +l: S.T(Nat.is_le(1n+n, h)), o: S.T(P.all_on(1n+v, h, rest))) -> S.T(P.all_on(1n+v, h, B.down(n, rest))):
  match n:
    case 0n:
      o
    case 1n++p:
      down_on(p, v, h, S.Cell{0n, 1n+p} <> rest, K.le_down(1n+p, h, l),
        K.and_i(S.on_board(1n+v, h, S.Cell{0n, 1n+p}), P.all_on(1n+v, h, rest), cell_on(1n+v, h, 0n, 1n+p, K.le_zero(v), l), o))

# It has the right length
# -----------------------

def len(xs: List<&2, S.Cell>) -> Nat:
  List.length(&2, S.Cell, xs)

def right_len(v: Nat, +y: Nat, +rest: List<&2, S.Cell>) -> {Nat.add(v, len(rest)) == len(B.right(v, y, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %right_len(p, y, S.Cell{1n+p, y} <> rest) : {1n+Nat.add(p, len(rest)) == _ : Nat}
      K.add_succ(p, len(rest))

def left_len(v: Nat, +y: Nat, +rest: List<&2, S.Cell>) -> {Nat.add(v, len(rest)) == len(B.left(v, y, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %left_len(p, y, rest) : {1n+Nat.add(p, len(rest)) == 1n+_ : Nat}
      {==}

def down_len(n: Nat, +rest: List<&2, S.Cell>) -> {Nat.add(n, len(rest)) == len(B.down(n, rest)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %down_len(p, S.Cell{0n, 1n+p} <> rest) : {1n+Nat.add(p, len(rest)) == _ : Nat}
      K.add_succ(p, len(rest))

def sweep_len(r: Nat, +v: Nat) -> {Nat.mul(Nat.double(r), v) == len(B.sweep(r, v)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n++q:
      %right_len(v, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v))) : {Nat.add(v, Nat.add(v, Nat.mul(Nat.double(q), v))) == _ : Nat}
      %left_len(v, Nat.double(q), B.sweep(q, v)) : {Nat.add(v, Nat.add(v, Nat.mul(Nat.double(q), v))) == Nat.add(v, _) : Nat}
      %sweep_len(q, v) : {Nat.add(v, Nat.add(v, Nat.mul(Nat.double(q), v))) == Nat.add(v, Nat.add(v, _)) : Nat}
      {==}

# a + (b + c) is b + (a + c)
def add_swap(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %K.add_succ(b, Nat.add(p, c)) : {1n+Nat.add(p, Nat.add(b, c)) == _ : Nat}
      %add_swap(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

def mul_succ(a: Nat, +b: Nat) -> {Nat.add(a, Nat.mul(a, b)) == Nat.mul(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %mul_succ(p, b) : {1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) == 1n+Nat.add(b, _) : Nat}
      %add_swap(p, b, Nat.mul(p, b)) : {1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) == 1n+_ : Nat}
      {==}

# one cell short of the whole board
def plan_len(+v: Nat, +q: Nat) -> {1n+len(B.zigzag(v, 1n+q)) == Nat.mul(Nat.double(1n+q), 1n+v) : Nat}:
  %down_len(1n+Nat.double(q), B.sweep(1n+q, v)) : {1n+_ == Nat.mul(Nat.double(1n+q), 1n+v) : Nat}
  %sweep_len(1n+q, v) : {1n+Nat.add(1n+Nat.double(q), _) == Nat.mul(Nat.double(1n+q), 1n+v) : Nat}
  mul_succ(Nat.double(1n+q), v)

# It visits every cell once
# -------------------------
# (x,y) is counted by skipping the stretches it is not on (`miss`) and finding
# it in the one it is on (`hit`).

def differs(a: Nat, b: Nat) -> Bool:
  Bool.not(Nat.is_eq(a, b))

def and_false(a: Bool) -> {False{} == a && False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the same cell up to a column or a row that differs
def apart_y(+ax: Nat, +x: Nat, +ay: Nat, +y: Nat, d: S.T(differs(ay, y))) -> {False{} == S.same(S.Cell{ax, ay}, S.Cell{x, y}) : Bool}:
  %K.no(Nat.is_eq(ay, y), d) : {False{} == Nat.is_eq(ax, x) && _ : Bool}
  and_false(Nat.is_eq(ax, x))

def apart_x(+ax: Nat, +x: Nat, +ay: Nat, +y: Nat, d: S.T(differs(ax, x))) -> {False{} == S.same(S.Cell{ax, ay}, S.Cell{x, y}) : Bool}:
  %K.no(Nat.is_eq(ax, x), d) : {False{} == _ && Nat.is_eq(ay, y) : Bool}
  {==}

# sweeping right visits the same cells as sweeping left
def left_cons(v: Nat, +c: S.Cell, +y: Nat, +a: S.Cell, +rest: List<&2, S.Cell>)
  -> {S.bump(S.same(a, c), S.count(c, B.left(v, y, rest))) == S.count(c, B.left(v, y, a <> rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %left_cons(p, c, y, a, rest) : {S.bump(S.same(a, c), S.bump(S.same(S.Cell{1n+p, y}, c), S.count(c, B.left(p, y, rest)))) == S.bump(S.same(S.Cell{1n+p, y}, c), _) : Nat}
      K.bump_swap(S.same(a, c), S.same(S.Cell{1n+p, y}, c), S.count(c, B.left(p, y, rest)))

def right_left(v: Nat, +c: S.Cell, +y: Nat, +rest: List<&2, S.Cell>) -> {S.count(c, B.left(v, y, rest)) == S.count(c, B.right(v, y, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %right_left(p, c, y, S.Cell{1n+p, y} <> rest) : {S.count(c, B.left(1n+p, y, rest)) == _ : Nat}
      left_cons(p, c, y, S.Cell{1n+p, y}, rest)

def left_miss_y(v: Nat, +x: Nat, +y: Nat, +yy: Nat, +rest: List<&2, S.Cell>, +d: S.T(differs(yy, y)))
  -> {S.count(S.Cell{x, y}, rest) == S.count(S.Cell{x, y}, B.left(v, yy, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %apart_y(1n+p, x, yy, y, d) : {S.count(S.Cell{x, y}, rest) == S.bump(_, S.count(S.Cell{x, y}, B.left(p, yy, rest))) : Nat}
      left_miss_y(p, x, y, yy, rest, d)

def gt_differs(x: Nat, p: Nat, l: S.T(Nat.is_lt(x, p))) -> S.T(differs(p, x)):
  match x p:
    case x2 0n:
      Empty.absurd(S.T(differs(0n, x2)), K.not_lt_zero(x2, l))
    case 0n 1n+q:
      Unit{}
    case 1n+x2 1n+q:
      gt_differs(x2, q, l)

def lt_differs(p: Nat, x: Nat, l: S.T(Nat.is_le(1n+p, x))) -> S.T(differs(p, x)):
  match p x:
    case p2 0n:
      Empty.absurd(S.T(differs(p2, 0n)), l)
    case 0n 1n+y:
      Unit{}
    case 1n+p2 1n+y:
      lt_differs(p2, y, l)

# a column past the end of the stretch
def left_miss_x(v: Nat, +x: Nat, +y: Nat, +yy: Nat, +rest: List<&2, S.Cell>, +l: S.T(Nat.is_le(v, x)))
  -> {S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.left(v, yy, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      %apart_x(1n+p, 1n+x, yy, y, lt_differs(p, x, l)) : {S.count(S.Cell{1n+x, y}, rest) == S.bump(_, S.count(S.Cell{1n+x, y}, B.left(p, yy, rest))) : Nat}
      left_miss_x(p, x, y, yy, rest, K.le_down(p, x, l))

# column 0 is not swept
def left_miss_0(v: Nat, +y: Nat, +yy: Nat, +rest: List<&2, S.Cell>) -> {S.count(S.Cell{0n, y}, rest) == S.count(S.Cell{0n, y}, B.left(v, yy, rest)) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n++p:
      left_miss_0(p, y, yy, rest)

def left_hit.pick(+x: Nat, +p: Nat, +y: Nat, +rest: List<&2, S.Cell>, o: Or({x == p : Nat}, S.T(Nat.is_lt(x, p))),
  ih: S.T(Nat.is_lt(x, p)) -> {1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.left(p, y, rest)) : Nat})
  -> {1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.left(1n+p, y, rest)) : Nat}:
  match o:
    case Inl{+e}:
      %e : {1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.left(1n+_, y, rest)) : Nat}
      %K.yes(S.same(S.Cell{1n+x, y}, S.Cell{1n+x, y}), K.same_refl(S.Cell{1n+x, y})) : {1n+S.count(S.Cell{1n+x, y}, rest) == S.bump(_, S.count(S.Cell{1n+x, y}, B.left(x, y, rest))) : Nat}
      %left_miss_x(x, x, y, y, rest, K.le_refl(x)) : {1n+S.count(S.Cell{1n+x, y}, rest) == 1n+_ : Nat}
      {==}
    case Inr{+u}:
      %apart_x(1n+p, 1n+x, y, y, gt_differs(x, p, u)) : {1n+S.count(S.Cell{1n+x, y}, rest) == S.bump(_, S.count(S.Cell{1n+x, y}, B.left(p, y, rest))) : Nat}
      ih(u)

def left_hit(v: Nat, +x: Nat, +y: Nat, +rest: List<&2, S.Cell>, l: S.T(Nat.is_lt(x, v)))
  -> {1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.left(v, y, rest)) : Nat}:
  match v:
    case 0n:
      Empty.absurd({1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, rest) : Nat}, K.not_lt_zero(x, l))
    case 1n++p:
      left_hit.pick(x, p, y, rest, K.lt_split(x, p, l), u => left_hit(p, x, y, rest, u))

# the same four facts about `right`
def right_miss_y(+v: Nat, +x: Nat, +y: Nat, +yy: Nat, +rest: List<&2, S.Cell>, d: S.T(differs(yy, y)))
  -> {S.count(S.Cell{x, y}, rest) == S.count(S.Cell{x, y}, B.right(v, yy, rest)) : Nat}:
  %right_left(v, S.Cell{x, y}, yy, rest) : {S.count(S.Cell{x, y}, rest) == _ : Nat}
  left_miss_y(v, x, y, yy, rest, d)

def right_miss_0(+v: Nat, +y: Nat, +yy: Nat, +rest: List<&2, S.Cell>) -> {S.count(S.Cell{0n, y}, rest) == S.count(S.Cell{0n, y}, B.right(v, yy, rest)) : Nat}:
  %right_left(v, S.Cell{0n, y}, yy, rest) : {S.count(S.Cell{0n, y}, rest) == _ : Nat}
  left_miss_0(v, y, yy, rest)

def right_hit(+v: Nat, +x: Nat, +y: Nat, +rest: List<&2, S.Cell>, l: S.T(Nat.is_lt(x, v)))
  -> {1n+S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.right(v, y, rest)) : Nat}:
  %right_left(v, S.Cell{1n+x, y}, y, rest) : {1n+S.count(S.Cell{1n+x, y}, rest) == _ : Nat}
  left_hit(v, x, y, rest, l)

# rows at or past 2r are not swept
def sweep_past(r: Nat, +v: Nat, +x: Nat, +y: Nat, +l: S.T(Nat.is_le(Nat.double(r), y))) -> {0n == S.count(S.Cell{x, y}, B.sweep(r, v)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n++q:
      +l1 = K.le_down(1n+Nat.double(q), y, l)
      %right_miss_y(v, x, y, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v)), lt_differs(1n+Nat.double(q), y, l)) : {0n == _ : Nat}
      %left_miss_y(v, x, y, Nat.double(q), B.sweep(q, v), lt_differs(Nat.double(q), y, l1)) : {0n == _ : Nat}
      sweep_past(q, v, x, y, K.le_down(Nat.double(q), y, l1))

def sweep_miss_0(r: Nat, +v: Nat, +y: Nat) -> {0n == S.count(S.Cell{0n, y}, B.sweep(r, v)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n++q:
      %right_miss_0(v, y, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v))) : {0n == _ : Nat}
      %left_miss_0(v, y, Nat.double(q), B.sweep(q, v)) : {0n == _ : Nat}
      sweep_miss_0(q, v, y)

# y is the lower row of the pair, or above the pair
def sweep_low(+q: Nat, +v: Nat, +x: Nat, +y: Nat, +lx: S.T(Nat.is_lt(x, v)), +u: S.T(Nat.is_lt(y, 1n+Nat.double(q))), o: Or({y == Nat.double(q) : Nat}, S.T(Nat.is_lt(y, Nat.double(q)))),
  ih: S.T(Nat.is_lt(y, Nat.double(q))) -> {1n == S.count(S.Cell{1n+x, y}, B.sweep(q, v)) : Nat}) -> {1n == S.count(S.Cell{1n+x, y}, B.sweep(1n+q, v)) : Nat}:
  match o:
    case Inl{+e}:
      %right_miss_y(v, 1n+x, y, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v)), gt_differs(y, 1n+Nat.double(q), u)) : {1n == _ : Nat}
      %e : {1n == S.count(S.Cell{1n+x, y}, B.left(v, _, B.sweep(q, v))) : Nat}
      %left_hit(v, x, y, B.sweep(q, v), lx) : {1n == _ : Nat}
      %sweep_past(q, v, 1n+x, y, K.le_eq(y, Nat.double(q), e)) : {1n == 1n+_ : Nat}
      {==}
    case Inr{+l}:
      %right_miss_y(v, 1n+x, y, 1n+Nat.double(q), B.left(v, Nat.double(q), B.sweep(q, v)), gt_differs(y, 1n+Nat.double(q), u)) : {1n == _ : Nat}
      %left_miss_y(v, 1n+x, y, Nat.double(q), B.sweep(q, v), gt_differs(y, Nat.double(q), l)) : {1n == _ : Nat}
      ih(l)

def sweep_pair(+q: Nat, +v: Nat, +x: Nat, +y: Nat, +lx: S.T(Nat.is_lt(x, v)), o: Or({y == 1n+Nat.double(q) : Nat}, S.T(Nat.is_lt(y, 1n+Nat.double(q)))),
  ih: S.T(Nat.is_lt(y, Nat.double(q))) -> {1n == S.count(S.Cell{1n+x, y}, B.sweep(q, v)) : Nat}) -> {1n == S.count(S.Cell{1n+x, y}, B.sweep(1n+q, v)) : Nat}:
  match o:
    case Inl{+e}:
      +l = K.le_eq(y, 1n+Nat.double(q), e)
      %e : {1n == S.count(S.Cell{1n+x, y}, B.right(v, _, B.left(v, Nat.double(q), B.sweep(q, v)))) : Nat}
      %right_hit(v, x, y, B.left(v, Nat.double(q), B.sweep(q, v)), lx) : {1n == _ : Nat}
      %left_miss_y(v, 1n+x, y, Nat.double(q), B.sweep(q, v), lt_differs(Nat.double(q), y, l)) : {1n == 1n+_ : Nat}
      %sweep_past(q, v, 1n+x, y, K.le_down(Nat.double(q), y, l)) : {1n == 1n+_ : Nat}
      {==}
    case Inr{+u}:
      sweep_low(q, v, x, y, lx, u, K.lt_split(y, Nat.double(q), u), ih)

def sweep_hit(r: Nat, +v: Nat, +x: Nat, +y: Nat, +lx: S.T(Nat.is_lt(x, v)), ly: S.T(Nat.is_lt(y, Nat.double(r)))) -> {1n == S.count(S.Cell{1n+x, y}, B.sweep(r, v)) : Nat}:
  match r:
    case 0n:
      Empty.absurd({1n == 0n : Nat}, K.not_lt_zero(y, ly))
    case 1n++q:
      sweep_pair(q, v, x, y, lx, K.lt_split(y, 1n+Nat.double(q), ly), u => sweep_hit(q, v, x, y, lx, u))

def down_miss_x(n: Nat, +x: Nat, +y: Nat, +rest: List<&2, S.Cell>) -> {S.count(S.Cell{1n+x, y}, rest) == S.count(S.Cell{1n+x, y}, B.down(n, rest)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      down_miss_x(p, x, y, S.Cell{0n, 1n+p} <> rest)

def down_miss_0(n: Nat, +rest: List<&2, S.Cell>) -> {S.count(B.corner(), rest) == S.count(B.corner(), B.down(n, rest)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      down_miss_0(p, S.Cell{0n, 1n+p} <> rest)

def down_past(n: Nat, +y: Nat, +rest: List<&2, S.Cell>, +l: S.T(Nat.is_le(n, y))) -> {S.count(S.Cell{0n, 1n+y}, rest) == S.count(S.Cell{0n, 1n+y}, B.down(n, rest)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %down_past(p, y, S.Cell{0n, 1n+p} <> rest, K.le_down(p, y, l)) : {S.count(S.Cell{0n, 1n+y}, rest) == _ : Nat}
      %apart_y(0n, 0n, 1n+p, 1n+y, lt_differs(p, y, l)) : {S.count(S.Cell{0n, 1n+y}, rest) == S.bump(_, S.count(S.Cell{0n, 1n+y}, rest)) : Nat}
      {==}

def down_hit.pick(+p: Nat, +y: Nat, +rest: List<&2, S.Cell>, o: Or({y == p : Nat}, S.T(Nat.is_lt(y, p))),
  ih: S.T(Nat.is_lt(y, p)) -> {1n+S.count(S.Cell{0n, 1n+y}, S.Cell{0n, 1n+p} <> rest) == S.count(S.Cell{0n, 1n+y}, B.down(p, S.Cell{0n, 1n+p} <> rest)) : Nat})
  -> {1n+S.count(S.Cell{0n, 1n+y}, rest) == S.count(S.Cell{0n, 1n+y}, B.down(1n+p, rest)) : Nat}:
  match o:
    case Inl{e}:
      %e : {1n+S.count(S.Cell{0n, 1n+y}, rest) == S.count(S.Cell{0n, 1n+y}, B.down(1n+_, rest)) : Nat}
      %down_past(y, y, S.Cell{0n, 1n+y} <> rest, K.le_refl(y)) : {1n+S.count(S.Cell{0n, 1n+y}, rest) == _ : Nat}
      %K.yes(S.same(S.Cell{0n, 1n+y}, S.Cell{0n, 1n+y}), K.same_refl(S.Cell{0n, 1n+y})) : {1n+S.count(S.Cell{0n, 1n+y}, rest) == S.bump(_, S.count(S.Cell{0n, 1n+y}, rest)) : Nat}
      {==}
    case Inr{+u}:
      %ih(u) : {1n+S.count(S.Cell{0n, 1n+y}, rest) == _ : Nat}
      %apart_y(0n, 0n, 1n+p, 1n+y, gt_differs(y, p, u)) : {1n+S.count(S.Cell{0n, 1n+y}, rest) == 1n+S.bump(_, S.count(S.Cell{0n, 1n+y}, rest)) : Nat}
      {==}

def down_hit(n: Nat, +y: Nat, +rest: List<&2, S.Cell>, l: S.T(Nat.is_lt(y, n))) -> {1n+S.count(S.Cell{0n, 1n+y}, rest) == S.count(S.Cell{0n, 1n+y}, B.down(n, rest)) : Nat}:
  match n:
    case 0n:
      Empty.absurd({1n+S.count(S.Cell{0n, 1n+y}, rest) == S.count(S.Cell{0n, 1n+y}, rest) : Nat}, K.not_lt_zero(y, l))
    case 1n++p:
      down_hit.pick(p, y, rest, K.lt_split(y, p, l), u => down_hit(p, y, S.Cell{0n, 1n+p} <> rest, u))

# a cell of the board, by where it lies: the corner, column 0, or a sweep
def zig_once(x: Nat, y: Nat, +v: Nat, +q: Nat, lx: S.T(Nat.is_lt(x, 1n+v)), ly: S.T(Nat.is_lt(y, Nat.double(1n+q))))
  -> S.T(P.once(S.Cell{x, y}, [B.corner()], B.zigzag(v, 1n+q))):
  match x y:
    case 0n 0n:
      %down_miss_0(1n+Nat.double(q), B.sweep(1n+q, v)) : S.T(Nat.is_eq(1n+_, 1n))
      %sweep_miss_0(1n+q, v, 0n) : S.T(Nat.is_eq(1n+_, 1n))
      Unit{}
    case 0n 1n++y2:
      %down_hit(1n+Nat.double(q), y2, B.sweep(1n+q, v), ly) : S.T(Nat.is_eq(_, 1n))
      %sweep_miss_0(1n+q, v, 1n+y2) : S.T(Nat.is_eq(1n+_, 1n))
      Unit{}
    case 1n++x2 +y2:
      %down_miss_x(1n+Nat.double(q), x2, y2, B.sweep(1n+q, v)) : S.T(Nat.is_eq(_, 1n))
      %sweep_hit(1n+q, v, x2, y2, lx, ly) : S.T(Nat.is_eq(_, 1n))
      Unit{}

def zig_row(x: Nat, +y: Nat, +v: Nat, +q: Nat, +lx: S.T(Nat.is_le(x, 1n+v)), +ly: S.T(Nat.is_lt(y, Nat.double(1n+q))))
  -> S.T(P.each.row(x, y, [B.corner()], B.zigzag(v, 1n+q))):
  match x:
    case 0n:
      Unit{}
    case 1n++p:
      K.and_i(P.once(S.Cell{p, y}, [B.corner()], B.zigzag(v, 1n+q)), P.each.row(p, y, [B.corner()], B.zigzag(v, 1n+q)),
        zig_once(p, y, v, q, K.le_lt(p, 1n+v, lx), ly), zig_row(p, y, v, q, K.le_down(p, 1n+v, lx), ly))

def zig_each(y: Nat, +v: Nat, +q: Nat, +ly: S.T(Nat.is_le(y, Nat.double(1n+q)))) -> S.T(P.each(y, 1n+v, [B.corner()], B.zigzag(v, 1n+q))):
  match y:
    case 0n:
      Unit{}
    case 1n++p:
      K.and_i(P.each.row(1n+v, p, [B.corner()], B.zigzag(v, 1n+q)), P.each(p, 1n+v, [B.corner()], B.zigzag(v, 1n+q)),
        zig_row(1n+v, p, v, q, K.le_refl(v), K.le_lt(p, Nat.double(1n+q), ly)), zig_each(p, v, q, K.le_down(p, Nat.double(1n+q), ly)))

# The opening certificate
# -----------------------

def zig_cert(+a: Nat, +b: Nat) -> S.T(P.cert(B.width(a), B.height(b), B.corner(), Nil{}, B.zigzag(1n+a, 1n+b))):
  Q.cert_make(B.width(a), B.height(b), B.corner(), Nil{}, B.zigzag(1n+a, 1n+b), Unit{},
    down_chain(1n+Nat.double(b), B.sweep(1n+b, 1n+a), sweep_chain(1n+b, a, S.Cell{0n, 1n+Nat.double(b)}, touch_x(0n, 1n+Nat.double(b)))),
    zig_each(B.height(b), 1n+a, b, K.le_refl(B.height(b))), Unit{},
    down_on(1n+Nat.double(b), 1n+a, B.height(b), B.sweep(1n+b, 1n+a), K.le_refl(Nat.double(b)),
      sweep_on(1n+b, 1n+a, B.height(b), K.le_refl(B.height(b)))))
