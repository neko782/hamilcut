# Style, not safety. The advisor looks for a certificate that reaches the apple
# sooner and hands it to the player as a hint. Nothing in here is trusted or
# proven: the player checks every hint, and bad advice only costs style.
#
# It works on the path head -> plan -> tail tip, with one local edit. When cells
# i and j of the path touch, the stretch between them can be cut out, as long as
# its two ends touch, so that it is a loop of its own. The loop is then merged
# back into the path where the two run side by side:
#
#     . . i   j . .          . . i - j . .
#         |   |        =>
#         +-S-+              the loop S joins another part of the path
#
# Cutting S before the apple and merging it after the apple brings the apple
# |S| moves closer. Edits that change no distance are used to shake the cycle
# loose when the way to the apple still is not straight.

import Base
import ./SPEC.bend as S
import ./player.bend as P

# Cells as numbers, 64 to a row
# -----------------------------

def code(c: S.Cell) -> U32:
  S.Cell{x, y} = c
  (U32.from_nat(x) + (U32.from_nat(y) * 64) : U32)

def cell(+n: U32) -> S.Cell:
  S.Cell{U32.to_nat((n % 64 : U32)), U32.to_nat((n / 64 : U32))}

def codes(xs: List<&2, S.Cell>, end: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      [end]
    case c <> t:
      code(c) <> codes(t, end)

def none() -> U32:
  4294967295

def gap(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, (a < b : U32), (b - a : U32), (a - b : U32))

def next_to(+a: U32, +b: U32) -> Bool:
  +d = gap(a, b)
  (U32.is_eq(d, 1) || U32.is_eq(d, 64))

def steps(+a: U32, +b: U32) -> U32:
  (gap((a % 64 : U32), (b % 64 : U32)) + gap((a / 64 : U32), (b / 64 : U32)) : U32)

# Lookup tables: a binary trie on the low bits of the key
# -------------------------------------------------------

type Tree is Data:
  Tip{}
  Leaf{v: U32}
  Node{l: Tree, r: Tree}

def side(k: U32) -> Bool:
  U32.is_eq((k .&. 1 : U32), 1)

def get(d: Nat, t: Tree, +k: U32) -> U32:
  match d t:
    case 0n Leaf{v}:
      v
    case 1n+p Node{l, r}:
      get(p, Bool.pick(Tree, side(k), r, l), U32.shrn(k, 1n))
    case _ _:
      none()

def set.join(s: Bool, l: Tree, r: Tree, new: Tree) -> Tree:
  match s:
    case True{}:
      Node{l, new}
    case False{}:
      Node{new, r}

def set(d: Nat, t: Tree, +k: U32, v: U32) -> Tree:
  match d t:
    case 0n _:
      Leaf{v}
    case 1n+p Node{+l, +r}:
      set.join(side(k), l, r, set(p, Bool.pick(Tree, side(k), r, l), U32.shrn(k, 1n), v))
    case 1n+p _:
      set.join(side(k), Tip{}, Tip{}, set(p, Tip{}, U32.shrn(k, 1n), v))

# cell -> place on the path, first place wins
def places(xs: List<&2, U32>, +i: U32) -> Tree:
  match xs:
    case Nil{}:
      Tip{}
    case c <> t:
      set(12n, places(t, (i + 1 : U32)), c, i)

# place -> cell
def line(xs: List<&2, U32>, +i: U32) -> Tree:
  match xs:
    case Nil{}:
      Tip{}
    case c <> t:
      set(12n, line(t, (i + 1 : U32)), i, c)

# Finding an edit
# ---------------

# The path of m cells with both lookups. ap is the place of the apple. `shake`
# looks for any edit that does not push the apple away, instead of a shortcut.
type Env is Data:
  Env{place: Tree, line: Tree, m: U32, ap: U32, shake: Bool}

# cut places i+1 .. j-1, open that loop between u and u+1, and merge it
# between places lo and lo+1
type Edit is Data:
  Edit{i: U32, j: U32, u: U32, lo: U32, flip: Bool}
  Keep{}

def found(e: Edit) -> Bool:
  match e:
    case Keep{}:
      False{}
    case _:
      True{}

def gain(e: Edit) -> U32:
  match e:
    case Edit{i, j, u, lo, flip}:
      (j - i - 1 : U32)
    case Keep{}:
      0

def place(e: Env, +c: U32) -> U32:
  Env{pl, ln, m, ap, shake} = e
  get(12n, pl, c)

def on_line(e: Env, +i: U32) -> U32:
  Env{pl, ln, m, ap, shake} = e
  get(12n, ln, i)

def may_merge(e: Env, +i: U32, +j: U32, +lo: U32) -> Bool:
  Env{pl, ln, m, +ap, +shake} = e
  ((lo >= j : U32) || (lo < i : U32))
    && ((lo >= ap : U32) || (shake && (i < ap : U32)))

def merge.take(ok: Bool, i: U32, j: U32, u: U32, lo: U32, flip: Bool, rest: Unit -> Edit) -> Edit:
  match ok:
    case True{}:
      Edit{i, j, u, lo, flip}
    case False{}:
      rest(Unit{})

# is the edge u, u+1 of the loop beside the path in direction d?
def merge.at(+e: Env, +i: U32, +j: U32, +u: U32, +p: U32, +q: U32, rest: Unit -> Edit) -> Edit:
  +lo = Bool.pick(U32, (p < q : U32), p, q)
  merge.take((U32.is_ne(p, none()) && U32.is_ne(q, none())) && (U32.is_eq(gap(p, q), 1) && may_merge(e, i, j, lo)),
    i, j, u, lo, (p < q : U32), rest)

def merge(n: Nat, +u: U32, +i: U32, +j: U32, +e: Env) -> Edit:
  match n:
    case 0n:
      Keep{}
    case 1n+p:
      +a = on_line(e, u)
      +b = on_line(e, (u + 1 : U32))
      merge.at(e, i, j, u, place(e, (a + 1 : U32)), place(e, (b + 1 : U32)),
        x => merge.at(e, i, j, u, place(e, (a - 1 : U32)), place(e, (b - 1 : U32)),
          x => merge.at(e, i, j, u, place(e, (a + 64 : U32)), place(e, (b + 64 : U32)),
            x => merge.at(e, i, j, u, place(e, (a - 64 : U32)), place(e, (b - 64 : U32)),
              x => merge(p, (u + 1 : U32), i, j, e)))))

def better(new: Edit, old: Edit) -> Edit:
  match new:
    case Keep{}:
      old
    case Edit{i, j, u, lo, flip}:
      Edit{i, j, u, lo, flip}

# is i -> j worth a look?
def worth(e: Env, +i: U32, +j: U32, old: Edit) -> Bool:
  Env{pl, ln, m, +ap, shake} = e
  match shake old:
    case True{} old2:
      (U32.is_ne(j, none()) && (j > i + 2 : U32)) && ((i >= ap : U32) || (j <= ap : U32))
    case False{} old2:
      (U32.is_ne(j, none()) && (j > i + 2 : U32)) && ((j <= ap : U32) && (j - i - 1 > gain(old2) : U32))

def cut.loop(ok: Bool, +e: Env, +i: U32, +j: U32, old: Edit) -> Edit:
  match ok:
    case True{}:
      better(merge(U32.to_nat((j - i - 2 : U32)), (i + 1 : U32), i, j, e), old)
    case False{}:
      old

def cut.look(ok: Bool, +e: Env, +i: U32, +j: U32, old: Edit) -> Edit:
  match ok:
    case True{}:
      cut.loop(next_to(on_line(e, (i + 1 : U32)), on_line(e, (j - 1 : U32))), e, i, j, old)
    case False{}:
      old

def cut(+e: Env, +i: U32, +j: U32, +old: Edit) -> Edit:
  cut.look(worth(e, i, j, old), e, i, j, old)

def scan.at(+e: Env, +i: U32, old: Edit) -> Edit:
  +c = on_line(e, i)
  cut(e, i, place(e, (c + 1 : U32)),
    cut(e, i, place(e, (c - 1 : U32)),
      cut(e, i, place(e, (c + 64 : U32)),
        cut(e, i, place(e, (c - 64 : U32)), old))))

def wrap(+i: U32, +m: U32) -> U32:
  Bool.pick(U32, (i + 1 >= m : U32), 0, (i + 1 : U32))

# the longest shortcut
def scan(n: Nat, +i: U32, +e: Env, old: Edit) -> Edit:
  match n:
    case 0n:
      old
    case 1n+p:
      scan(p, (i + 1 : U32), e, scan.at(e, i, old))

def size(e: Env) -> U32:
  Env{pl, ln, m, ap, shake} = e
  m

def first.or(+e: Edit, rest: Unit -> Edit, hit: Bool) -> Edit:
  match hit:
    case True{}:
      e
    case False{}:
      rest(Unit{})

# the first edit from place i on, going round
def first(n: Nat, +i: U32, +e: Env) -> Edit:
  match n:
    case 0n:
      Keep{}
    case 1n+p:
      +here = scan.at(e, i, Keep{})
      first.or(here, u => first(p, wrap(i, size(e)), e), found(here))

# Making it
# ---------

def take(+a: U32, +b: U32, xs: List<&2, U32>) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, xs, U32.to_nat(a)), U32.to_nat((b - a : U32)))

def turned(flip: Bool, xs: List<&2, U32>) -> List<&2, U32>:
  match flip:
    case True{}:
      List.reverse(&2, U32, xs)
    case False{}:
      xs

def join(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def rebuild(late: Bool, +i: U32, +j: U32, +lo: U32, +m: U32, loop: List<&2, U32>, +xs: List<&2, U32>) -> List<&2, U32>:
  match late:
    case True{}:
      join(take(0, (i + 1 : U32), xs), join(take(j, (lo + 1 : U32), xs), join(loop, take((lo + 1 : U32), m, xs))))
    case False{}:
      join(take(0, (lo + 1 : U32), xs), join(loop, join(take((lo + 1 : U32), (i + 1 : U32), xs), take(j, m, xs))))

def make(e: Edit, +m: U32, +xs: List<&2, U32>) -> List<&2, U32>:
  match e:
    case Keep{}:
      xs
    case Edit{+i, +j, +u, +lo, flip}:
      rebuild((lo >= j : U32), i, j, lo, m,
        turned(flip, join(take((u + 1 : U32), j, xs), take((i + 1 : U32), (u + 1 : U32), xs))), xs)

# Searching
# ---------

# a path and how far along it the apple is
type Way is Data:
  Way{dist: U32, xs: List<&2, U32>}

def env(+xs: List<&2, U32>, +m: U32, apple: U32, shake: Bool) -> Env:
  +pl = places(xs, 0)
  Env{pl, line(xs, 0), m, get(12n, pl, apple), shake}

def shortcut(+e: Env) -> Edit:
  Env{pl, ln, m, ap, shake} = e
  scan(U32.to_nat(ap), 0, e, Keep{})

# take shortcuts until there is none; also says how far the apple is
def shorten.go(n: Nat, +m: U32, +apple: U32, +xs: List<&2, U32>, +e: Env, +ed: Edit, hit: Bool, go: List<&2, U32> -> Way) -> Way:
  match hit:
    case True{}:
      go(make(ed, m, xs))
    case False{}:
      Way{place(e, apple), xs}

def shorten(n: Nat, +m: U32, +apple: U32, +xs: List<&2, U32>) -> Way:
  match n:
    case 0n:
      Way{none(), xs}
    case 1n++p:
      +e = env(xs, m, apple, False{})
      +ed = shortcut(e)
      shorten.go(p, m, apple, xs, e, ed, found(ed), ys => shorten(p, m, apple, ys))

# a step of xorshift
def random(+s: U32) -> U32:
  +a = (s .^. U32.shln(s, 13n) : U32)
  +b = (a .^. U32.shrn(a, 17n) : U32)
  (b .^. U32.shln(b, 5n) : U32)

def sooner(+old: Way, +new: Way) -> Way:
  Way{+a, xs} = old
  Way{+b, ys} = new
  Bool.pick(Way, (b <= a : U32), Way{b, ys}, Way{a, xs})

def shaken(+seed: U32, +m: U32, +apple: U32, +xs: List<&2, U32>) -> List<&2, U32>:
  make(first(U32.to_nat(m), (seed % m : U32), env(xs, m, apple, True{})), m, xs)

def try.if(straight: Bool, +old: Way, go: Unit -> Way) -> Way:
  match straight:
    case True{}:
      old
    case False{}:
      go(Unit{})

# while the way to the apple has a detour, shake and shorten, n times
def try(n: Nat, +seed: U32, +m: U32, +apple: U32, +least: U32, +best: Way) -> Way:
  match n:
    case 0n:
      best
    case 1n+p:
      Way{+d, +xs} = best
      try.if((d <= least : U32), best,
        u => try(p, random(seed), m, apple, least, sooner(best, shorten(64n, m, apple, shaken(seed, m, apple, xs)))))

# Advice
# ------

def cells(xs: List<&2, U32>, end: List<&2, S.Cell>) -> List<&2, S.Cell>:
  match xs:
    case Nil{}:
      end
    case _ <> Nil{}:
      end
    case c <> t:
      cell(c) <> cells(t, end)

def tip(eats: Bool, c: S.Cell) -> List<&2, S.Cell>:
  match eats:
    case True{}:
      Nil{}
    case False{}:
      [c]

# a path head, n, .., tail tip as the hint to go to n
def hint(best: Way, +apple: U32, last: S.Cell) -> List<&2, P.Hint>:
  Way{d, xs} = best
  match xs:
    case h <> +n <> t:
      [P.Hint{cell(n), cells(t, tip(U32.is_eq(n, apple), last))}]
    case _:
      Nil{}

def advise(+seed: U32, tries: Nat, s: P.Player) -> List<&2, P.Hint>:
  match s:
    case P.Player{S.Playing{+head, +body, apple}, plan, patience}:
      +last = P.last(body, head)
      +xs = {code(head) <> codes(plan, code(last)) : List<&2, U32>}
      +m = U32.from_nat(List.length(&2, U32, xs))
      +a = code(apple)
      hint(try(tries, seed, m, a, steps(code(head), a), shorten(64n, m, a, xs)), a, last)
    case _:
      Nil{}
