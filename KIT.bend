# Small lemmas about Base and the rules that the proofs are built from.

import Base
import ./SPEC.bend as S
import ./player.bend as P

def sym(-A: Type, -a: A, -b: A, e: {a == b : A}) -> {b == a : A}:
  %e : {_ == a : A}
  {==}

# Booleans as types
# -----------------

def and_l(a: Bool, -b: Bool, w: S.T(a && b)) -> S.T(a):
  match a:
    case True{}:
      Unit{}
    case False{}:
      w

def and_r(a: Bool, -b: Bool, w: S.T(a && b)) -> S.T(b):
  match a:
    case True{}:
      w
    case False{}:
      Empty.absurd(S.T(b), w)

def and_i(a: Bool, -b: Bool, x: S.T(a), y: S.T(b)) -> S.T(a && b):
  match a:
    case True{}:
      y
    case False{}:
      x

def or_l(a: Bool, -b: Bool, w: S.T(a)) -> S.T(a || b):
  match a:
    case True{}:
      Unit{}
    case False{}:
      Empty.absurd(S.T(b), w)

def or_r(a: Bool, -b: Bool, w: S.T(b)) -> S.T(a || b):
  match a:
    case True{}:
      Unit{}
    case False{}:
      w

def yes(b: Bool, w: S.T(b)) -> {True{} == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({True{} == False{} : Bool}, w)

def no(b: Bool, w: S.T(Bool.not(b))) -> {False{} == b : Bool}:
  match b:
    case True{}:
      Empty.absurd({False{} == True{} : Bool}, w)
    case False{}:
      {==}

def true_false(e: {True{} == False{} : Bool}) -> Empty:
  %e : S.T(_)
  Unit{}

def or_comm(a: Bool, b: Bool) -> {a || b == b || a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# Nat
# ---

def eq_refl(n: Nat) -> S.T(Nat.is_eq(n, n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      eq_refl(p)

def eq_sound(a: Nat, b: Nat, w: S.T(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, w)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, w)
    case 1n+p 1n+q:
      %eq_sound(p, q, w) : {1n+p == 1n+_ : Nat}
      {==}

def eq_sym(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      eq_sym(p, q)

def lt_split.up(-x: Nat, -p: Nat, o: Or({x == p : Nat}, S.T(Nat.is_lt(x, p)))) -> Or({1n+x == 1n+p : Nat}, S.T(Nat.is_lt(1n+x, 1n+p))):
  match o:
    case Inl{e}:
      Inl{%e : {1n+x == 1n+_ : Nat}
          {==}}
    case Inr{u}:
      Inr{u}

def lt_split(x: Nat, p: Nat, w: S.T(Nat.is_lt(x, 1n+p))) -> Or({x == p : Nat}, S.T(Nat.is_lt(x, p))):
  match x p:
    case 0n 0n:
      Inl{{==}}
    case 0n 1n+q:
      Inr{Unit{}}
    case 1n 0n:
      Empty.absurd(Or({1n == 0n : Nat}, S.T(Nat.is_lt(1n, 0n))), w)
    case 2n+z 0n:
      Empty.absurd(Or({2n+z == 0n : Nat}, S.T(Nat.is_lt(2n+z, 0n))), w)
    case 1n+y 1n+q:
      lt_split.up(y, q, lt_split(y, q, w))

def not_lt_zero(x: Nat, w: S.T(Nat.is_lt(x, 0n))) -> Empty:
  match x:
    case 0n:
      w
    case 1n+y:
      w

def add_succ(a: Nat, -b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def le_refl(n: Nat) -> S.T(Nat.is_le(n, n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      le_refl(p)

def le_eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> S.T(Nat.is_le(b, a)):
  %e : S.T(Nat.is_le(_, a))
  le_refl(a)

def le_zero(n: Nat) -> S.T(Nat.is_le(0n, n)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Unit{}

def le_trans(a: Nat, b: Nat, c: Nat, u: S.T(Nat.is_le(a, b)), v: S.T(Nat.is_le(b, c))) -> S.T(Nat.is_le(a, c)):
  match a b c:
    case 0n b2 c2:
      le_zero(c2)
    case 1n+a2 0n c2:
      Empty.absurd(S.T(Nat.is_le(1n+a2, c2)), u)
    case 1n+a2 1n+b2 0n:
      Empty.absurd(S.T(Nat.is_le(1n+a2, 0n)), v)
    case 1n+a2 1n+b2 1n+c2:
      le_trans(a2, b2, c2, u, v)

def le_up(a: Nat, b: Nat, u: S.T(Nat.is_le(a, b))) -> S.T(Nat.is_le(a, 1n+b)):
  match a b:
    case 0n b2:
      Unit{}
    case 1n+a2 0n:
      Empty.absurd(S.T(Nat.is_le(1n+a2, 1n)), u)
    case 1n+a2 1n+b2:
      le_up(a2, b2, u)

# 1 + a <= b is a < b
def le_lt(a: Nat, b: Nat, u: S.T(Nat.is_le(1n+a, b))) -> S.T(Nat.is_lt(a, b)):
  match a b:
    case a2 0n:
      Empty.absurd(S.T(Nat.is_lt(a2, 0n)), u)
    case 0n 1n+b2:
      Unit{}
    case 1n+a2 1n+b2:
      le_lt(a2, b2, u)

def le_down(+a: Nat, +b: Nat, u: S.T(Nat.is_le(1n+a, b))) -> S.T(Nat.is_le(a, b)):
  le_trans(a, 1n+a, b, le_up(a, a, le_refl(a)), u)

def le_add_l(a: Nat, +b: Nat) -> S.T(Nat.is_le(b, Nat.add(a, b))):
  match a:
    case 0n:
      le_refl(b)
    case 1n++p:
      le_up(b, Nat.add(p, b), le_add_l(p, b))

def le_add_r(a: Nat, b: Nat) -> S.T(Nat.is_le(a, Nat.add(a, b))):
  match a:
    case 0n:
      le_zero(b)
    case 1n+p:
      le_add_r(p, b)

# a <= b gives a + c <= b + c
def le_add(a: Nat, b: Nat, +c: Nat, u: S.T(Nat.is_le(a, b))) -> S.T(Nat.is_le(Nat.add(a, c), Nat.add(b, c))):
  match a b:
    case 0n b2:
      le_add_l(b2, c)
    case 1n+a2 0n:
      Empty.absurd(S.T(Nat.is_le(1n+Nat.add(a2, c), c)), u)
    case 1n+a2 1n+b2:
      le_add(a2, b2, c, u)

# b <= c gives a + b <= a + c
def le_add2(a: Nat, -b: Nat, -c: Nat, u: S.T(Nat.is_le(b, c))) -> S.T(Nat.is_le(Nat.add(a, b), Nat.add(a, c))):
  match a:
    case 0n:
      u
    case 1n+p:
      le_add2(p, b, c, u)

# Cells
# -----

def same_refl(c: S.Cell) -> S.T(S.same(c, c)):
  match c:
    case S.Cell{+x, +y}:
      and_i(Nat.is_eq(x, x), Nat.is_eq(y, y), eq_refl(x), eq_refl(y))

def near_sym(+a: Nat, +b: Nat) -> {S.near(a, b) == S.near(b, a) : Bool}:
  %eq_sym(a, 1n+b) : {Nat.is_eq(1n+a, b) || Nat.is_eq(a, 1n+b) == _ || Nat.is_eq(b, 1n+a) : Bool}
  %eq_sym(1n+a, b) : {Nat.is_eq(1n+a, b) || Nat.is_eq(a, 1n+b) == Nat.is_eq(a, 1n+b) || _ : Bool}
  or_comm(Nat.is_eq(1n+a, b), Nat.is_eq(a, 1n+b))

def touch_eq(a: S.Cell, b: S.Cell) -> {S.touch(a, b) == S.touch(b, a) : Bool}:
  match a b:
    case S.Cell{+ax, +ay} S.Cell{+bx, +by}:
      %eq_sym(ax, bx) : {S.touch(S.Cell{ax, ay}, S.Cell{bx, by}) == (_ && S.near(by, ay)) || (Nat.is_eq(by, ay) && S.near(bx, ax)) : Bool}
      %eq_sym(ay, by) : {S.touch(S.Cell{ax, ay}, S.Cell{bx, by}) == (Nat.is_eq(ax, bx) && S.near(by, ay)) || (_ && S.near(bx, ax)) : Bool}
      %near_sym(ay, by) : {S.touch(S.Cell{ax, ay}, S.Cell{bx, by}) == (Nat.is_eq(ax, bx) && _) || (Nat.is_eq(ay, by) && S.near(bx, ax)) : Bool}
      %near_sym(ax, bx) : {S.touch(S.Cell{ax, ay}, S.Cell{bx, by}) == (Nat.is_eq(ax, bx) && S.near(ay, by)) || (Nat.is_eq(ay, by) && _) : Bool}
      {==}

def touch_sym(+a: S.Cell, +b: S.Cell, w: S.T(S.touch(a, b))) -> S.T(S.touch(b, a)):
  %touch_eq(a, b) : S.T(_)
  w

# Counting
# --------

def bump_swap(a: Bool, b: Bool, -n: Nat) -> {P.bump(a, P.bump(b, n)) == P.bump(b, P.bump(a, n)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the snake with its tail tip is the snake without it, plus the tip
def count_front(+c: S.Cell, body: List<&2, S.Cell>, +head: S.Cell)
  -> {P.count(c, head <> body) == P.bump(S.same(P.last(body, head), c), P.count(c, S.front(body, head))) : Nat}:
  match body:
    case Nil{}:
      {==}
    case +x <> +t:
      %bump_swap(S.same(head, c), S.same(P.last(t, x), c), P.count(c, S.front(t, x))) : {P.count(c, head <> x <> t) == _ : Nat}
      %count_front(c, t, x) : {P.count(c, head <> x <> t) == P.bump(S.same(head, c), _) : Nat}
      {==}

def count_snoc(+c: S.Cell, xs: List<&2, S.Cell>, +tip: S.Cell)
  -> {P.bump(S.same(tip, c), P.count(c, xs)) == P.count(c, List.append(&2, S.Cell, xs, [tip])) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +t:
      %count_snoc(c, t, tip) : {P.bump(S.same(tip, c), P.bump(S.same(x, c), P.count(c, t))) == P.bump(S.same(x, c), _) : Nat}
      bump_swap(S.same(tip, c), S.same(x, c), P.count(c, t))

def len_snoc(xs: List<&2, S.Cell>, -tip: S.Cell)
  -> {1n+List.length(&2, S.Cell, xs) == List.length(&2, S.Cell, List.append(&2, S.Cell, xs, [tip])) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case x <> t:
      %len_snoc(t, tip) : {2n+List.length(&2, S.Cell, t) == 1n+_ : Nat}
      {==}

# moving a count from one addend to the other
def trade(a: Bool, b: Bool, +f: Nat, r: Nat)
  -> {Nat.add(P.bump(b, f), P.bump(a, r)) == Nat.add(P.bump(a, f), P.bump(b, r)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      %add_succ(f, r) : {_ == 1n+Nat.add(f, r) : Nat}
      {==}
    case False{} True{}:
      %add_succ(f, r) : {1n+Nat.add(f, r) == _ : Nat}
      {==}
    case False{} False{}:
      {==}

def is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      False{}

# a count that starts at zero, read off `once`
def zero_add(a: Nat, -b: Nat, +z: S.T(is_zero(a)), w: S.T(Nat.is_eq(Nat.add(a, b), 1n))) -> S.T(Nat.is_eq(b, 1n)):
  match a:
    case 0n:
      w
    case 1n+p:
      Empty.absurd(S.T(Nat.is_eq(b, 1n)), z)

def zero_cons(b: Bool, -n: Nat, -r: Bool, a: S.T(Bool.not(b) && r), f: S.T(r) -> S.T(is_zero(n))) -> S.T(is_zero(P.bump(b, n))):
  match b:
    case True{}:
      a
    case False{}:
      f(a)

# absent means counted zero times
def absent_zero(+c: S.Cell, xs: List<&2, S.Cell>, a: S.T(S.absent(c, xs))) -> S.T(is_zero(P.count(c, xs))):
  match xs:
    case Nil{}:
      Unit{}
    case +x <> +t:
      zero_cons(S.same(x, c), P.count(c, t), S.absent(c, t), a, r => absent_zero(c, t, r))

def absent_cons(b: Bool, -n: Nat, -r: Bool, z: S.T(is_zero(P.bump(b, n))), f: S.T(is_zero(n)) -> S.T(r)) -> S.T(Bool.not(b) && r):
  match b:
    case True{}:
      z
    case False{}:
      f(z)

def zero_absent(+c: S.Cell, xs: List<&2, S.Cell>, z: S.T(is_zero(P.count(c, xs)))) -> S.T(S.absent(c, xs)):
  match xs:
    case Nil{}:
      Unit{}
    case +x <> +t:
      absent_cons(S.same(x, c), P.count(c, t), S.absent(c, t), z, r => zero_absent(c, t, r))
