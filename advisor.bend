# Style, not safety. The advisor looks for a certificate that reaches the apple
# sooner and hands it to the player as a hint. Nothing in here is trusted or
# proven: the player checks every hint, and bad advice only costs style.
#
# It works on the path head -> plan -> tail tip, whose two ends stay put, and
# makes thousands of small random edits. Each starts from two steps of the path
# that run side by side, a-b and c-d, and joins them the other way, a-c and b-d:
#
#     a - b        a   b
#              =>  |   |
#     c - d        c   d
#
# If the path runs through both in the same direction, this turns the stretch
# between them around, and it is a path again. Otherwise it cuts the stretch off
# as a loop, which is then merged back in where it runs beside the rest.
#
# An edit may make the way to the apple a little longer than the best way so
# far, but not by more than `slack`. That is what gets it out of dead ends.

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

def steps(+a: U32, +b: U32) -> U32:
  (gap((a % 64 : U32), (b % 64 : U32)) + gap((a / 64 : U32), (b / 64 : U32)) : U32)

# Lookup tables for the picture: a binary trie on the low bits of the key
# -----------------------------------------------------------------------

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

# The path
# --------

# One array, changed in place: the place of cell c at c, and the cell at place i
# at 4096 + i. A cell that is not on the path is at place none().

def slots() -> U32:
  4096

def put.cells(xs: List<&2, U32>, +i: U32, a: Array<U32>) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case +c <> t:
      a[(slots() + i : U32)] <- c
      # the first place wins: a snake of one cell is both ends of the path
      b = put.cells(t, (i + 1 : U32), a)
      b[c] <- i

def load(xs: List<&2, U32>) -> Array<U32>:
  put.cells(xs, 0, [none() : U32*8192n])

# the first n cells, before acc; r is the array and the last of them
def save(n: Nat, r: Array<U32> & U32, acc: List<&2, U32>) -> Array<U32> & List<&2, U32>:
  match n r:
    case 0n Tuple{a, c}:
      (a, acc)
    case 1n++p Tuple{a, c}:
      save(p, a[(slots() + U32.from_nat(p) - 1 : U32)], c <> acc)

def flip.to(r: Array<U32> & U32, +x: U32, +i: U32, +j: U32) -> Array<U32>:
  (a, +y) = r
  a[(slots() + i : U32)] <- y
  a[(slots() + j : U32)] <- x
  a[y] <- i
  a[x] <- j

def flip.from(r: Array<U32> & U32, +i: U32, +j: U32) -> Array<U32>:
  (a, x) = r
  flip.to(a[(slots() + j : U32)], x, i, j)

# exchange places i and j
def flip(a: Array<U32>, +i: U32, +j: U32) -> Array<U32>:
  flip.from(a[(slots() + i : U32)], i, j)

# turn around n pairs, from places lo and hi inwards
def turn.go(n: Nat, a: Array<U32>, +lo: U32, +hi: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      turn.go(p, flip(a, lo, hi), (lo + 1 : U32), (hi - 1 : U32))

# turn around the n places from lo
def turn(a: Array<U32>, +lo: U32, +n: U32) -> Array<U32>:
  turn.go(U32.to_nat((n / 2 : U32)), a, lo, (lo + n - 1 : U32))

# Edits
# -----

# the path, and the place of the apple on it
type Way is Type:
  Way{a: Array<U32>, ap: U32}

def same_way(ok: Bool, a: Array<U32>, +ap: U32, +to: U32, +lo: U32, +hi: U32) -> Way:
  match ok:
    case True{}:
      Way{turn(a, lo, (hi - lo + 1 : U32)), to}
    case False{}:
      Way{a, ap}

def reversal(a: Array<U32>, +ap: U32, +limit: U32, +lo: U32, +hi: U32) -> Way:
  +to = Bool.pick(U32, (lo <= ap : U32) && (ap <= hi : U32), (lo + hi - ap : U32), ap)
  same_way((to <= limit : U32), a, ap, to, lo, hi)

# Places s .. s+x-1, s+x .. s+x+y-1 and the next z hold X Y Z. Make it Z Y X, or
# Z with X and Y turned around, in reverse or not.
def later(back: Bool, a: Array<U32>, +s: U32, +x: U32, +y: U32, +z: U32) -> Array<U32>:
  match back:
    case False{}:
      turn(turn(turn(turn(a, s, (x + y + z : U32)), s, z), (s + z : U32), y), (s + z + y : U32), x)
    case True{}:
      turn(turn(turn(turn(turn(a, s, (x + y + z : U32)), s, z), (s + z : U32), (x + y : U32)), (s + z : U32), x), (s + z + x : U32), y)

# the same with Z first: Z X Y becomes Y X Z, or X and Y turned around, then Z
def sooner(back: Bool, a: Array<U32>, +s: U32, +x: U32, +y: U32, +z: U32) -> Array<U32>:
  match back:
    case False{}:
      turn(turn(turn(turn(a, s, (x + y + z : U32)), s, y), (s + y : U32), x), (s + y + x : U32), z)
    case True{}:
      turn(turn(turn(turn(turn(a, s, (x + y + z : U32)), (s + x + y : U32), z), s, (x + y : U32)), s, x), (s + x : U32), y)

def move(after: Bool, back: Bool, a: Array<U32>, +lo: U32, +hi: U32, +u: U32, +v: U32) -> Array<U32>:
  match after:
    case True{}:
      later(back, a, lo, (u - lo + 1 : U32), (hi - u : U32), (v - hi : U32))
    case False{}:
      sooner(back, a, (v + 1 : U32), (u - lo + 1 : U32), (hi - u : U32), (lo - v - 1 : U32))

# Where the apple goes when the loop lo .. hi, opened after place u, moves to
# right after place v.
def lands(+ap: U32, +lo: U32, +hi: U32, +u: U32, +v: U32, +back: Bool) -> U32:
  +n = (hi - lo + 1 : U32)
  +after = (v > hi : U32)
  +start = Bool.pick(U32, after, (v + 1 - n : U32), (v + 1 : U32))
  +turned = Bool.pick(U32, back, ((u + n - ap) % n : U32), ((ap + n - u - 1) % n : U32))
  Bool.pick(U32, (lo <= ap : U32) && (ap <= hi : U32), (start + turned : U32),
    Bool.pick(U32, after && ((ap > hi : U32) && (ap <= v : U32)), (ap - n : U32),
      Bool.pick(U32, Bool.not(after) && ((ap < lo : U32) && (ap > v : U32)), (ap + n : U32), ap)))

def outside(+p: U32, +lo: U32, +hi: U32) -> Bool:
  U32.is_ne(p, none()) && ((p < lo : U32) || (p > hi : U32))

def across(+x: U32, +y: U32) -> U32:
  Bool.pick(U32, U32.is_eq(gap(x, y), 1), 64, 1)

# the cell beside x, where x and y are neighbours; side picks one of the two
def beside(side: Bool, +x: U32, +y: U32) -> U32:
  Bool.pick(U32, side, (x + across(x, y) : U32), (x - across(x, y) : U32))

# a look at one step of the loop: can it be merged there, after which place, and
# in which direction
type Probe is Type:
  Probe{a: Array<U32>, ok: Bool, v: U32, back: Bool}

def probe.q(r: Array<U32> & U32, +p: U32, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  (a, +q) = r
  +v = U32.min(p, q)
  +back = (p < q : U32)
  Probe{a, (outside(p, lo, hi) && outside(q, lo, hi)) && (U32.is_eq(gap(p, q), 1) && (lands(ap, lo, hi, u, v, back) <= limit : U32)), v, back}

def probe.p(r: Array<U32> & U32, +f: U32, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  (a, p) = r
  probe.q(a[f], p, ap, limit, lo, hi, u)

def probe.y(r: Array<U32> & U32, +x: U32, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  (a, +y) = r
  probe.p(a[beside(side, x, y)], beside(side, y, x), ap, limit, lo, hi, u)

def round(+u: U32, +lo: U32, +hi: U32) -> U32:
  Bool.pick(U32, U32.is_eq(u, hi), lo, (u + 1 : U32))

def probe.x(r: Array<U32> & U32, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  (a, x) = r
  probe.y(a[(slots() + round(u, lo, hi) : U32)], x, side, ap, limit, lo, hi, u)

def probe(a: Array<U32>, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  probe.x(a[(slots() + u : U32)], side, ap, limit, lo, hi, u)

# Merge the loop at the first step that allows it, from place u on, going round.
# r is the look at u on this side; n more follow.
def merge(n: Nat, r: Probe, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Way:
  match n r:
    case _ Probe{a, True{}, +v, +back}:
      Way{move((v > hi : U32), back, a, lo, hi, u, v), lands(ap, lo, hi, u, v, back)}
    case 1n+p Probe{a, False{}, v, back}:
      +next = Bool.pick(U32, side, round(u, lo, hi), u)
      merge(p, probe(a, Bool.not(side), ap, limit, lo, hi, next), Bool.not(side), ap, limit, lo, hi, next)
    case 0n Probe{a, False{}, v, back}:
      Way{a, ap}

def detach(big: Bool, a: Array<U32>, +ap: U32, +limit: U32, +seed: U32, +lo: U32, +hi: U32) -> Way:
  match big:
    case True{}:
      +n = (hi - lo + 1 : U32)
      +u = (lo + seed % n : U32)
      merge(U32.to_nat((2 * n : U32)), probe(a, False{}, ap, limit, lo, hi, u), False{}, ap, limit, lo, hi, u)
    case False{}:
      Way{a, ap}

def edit.go(along: Bool, against: Bool, a: Array<U32>, +ap: U32, +limit: U32, +seed: U32, +i: U32, +j: U32) -> Way:
  match along against:
    case True{} _:
      reversal(a, ap, limit, (U32.min(i, j) + 1 : U32), U32.max(i, j))
    case False{} True{}:
      +lo = Bool.pick(U32, (i < j : U32), (i + 1 : U32), j)
      +hi = Bool.pick(U32, (i < j : U32), (j - 1 : U32), i)
      detach((hi >= lo + 3 : U32), a, ap, limit, seed, lo, hi)
    case False{} False{}:
      Way{a, ap}

def edit.k(r: Array<U32> & U32, +j: U32, +ap: U32, +limit: U32, +seed: U32, +i: U32) -> Way:
  (a, +k) = r
  +on = U32.is_ne(j, none()) && U32.is_ne(k, none())
  edit.go(on && U32.is_eq(k, (j + 1 : U32)), on && U32.is_eq(j, (k + 1 : U32)), a, ap, limit, U32.shrn(seed, 8n), i, j)

def edit.j(r: Array<U32> & U32, +d: U32, +ap: U32, +limit: U32, +seed: U32, +i: U32) -> Way:
  (a, j) = r
  edit.k(a[d], j, ap, limit, seed, i)

def edit.y(r: Array<U32> & U32, +x: U32, +ap: U32, +limit: U32, +seed: U32, +i: U32) -> Way:
  (a, +y) = r
  +side = U32.is_eq((seed .&. 1 : U32), 0)
  edit.j(a[beside(side, x, y)], beside(side, y, x), ap, limit, seed, i)

def edit.x(r: Array<U32> & U32, +ap: U32, +limit: U32, +seed: U32, +i: U32) -> Way:
  (a, x) = r
  edit.y(a[(slots() + i + 1 : U32)], x, ap, limit, seed, i)

# One edit at the step from place i on. An edit that would put the apple at a
# place past limit is not made.
def edit(w: Way, +limit: U32, +seed: U32, +i: U32) -> Way:
  Way{a, ap} = w
  edit.x(a[(slots() + i : U32)], ap, limit, seed, i)

# Searching
# ---------

# a step of xorshift
def random(+s: U32) -> U32:
  +a = (s .^. U32.shln(s, 13n) : U32)
  +b = (a .^. U32.shrn(a, 17n) : U32)
  (b .^. U32.shln(b, 5n) : U32)

def slack() -> U32:
  6

# half of the edits start before the apple, the others anywhere
def start(+seed: U32, +m: U32, +ap: U32) -> U32:
  (U32.shrn(seed, 2n) % Bool.pick(U32, U32.is_eq((seed .&. 2 : U32), 0), U32.min((ap + 1 : U32), (m - 1 : U32)), (m - 1 : U32)) : U32)

# a search: the path now, and the best one so far
type Live is Type:
  Live{a: Array<U32>, ap: U32, best: U32, kept: List<&2, U32>}

def live(r: Array<U32> & List<&2, U32>, +ap: U32) -> Live:
  (a, xs) = r
  Live{a, ap, ap, xs}

def learn.if(closer: Bool, a: Array<U32>, +m: U32, +ap: U32, best: U32, kept: List<&2, U32>) -> Live:
  match closer:
    case True{}:
      live(save(U32.to_nat(m), a[(slots() + m - 1 : U32)], Nil{}), ap)
    case False{}:
      Live{a, ap, best, kept}

# keep the path if the apple is sooner on it
def learn(w: Way, +m: U32, +best: U32, kept: List<&2, U32>) -> Live:
  Way{a, +ap} = w
  learn.if((ap < best : U32), a, m, ap, best, kept)

def result(l: Live) -> List<&2, U32>:
  Live{a, ap, best, kept} = l
  kept

# one edit, unless the way is straight already
def attempt(l: Live, +m: U32, +seed: U32) -> Live:
  Live{a, +ap, +best, kept} = l
  learn(edit(Way{a, ap}, (best + slack() : U32), seed, start(seed, m, ap)), m, best, kept)

def straight(l: Live, +least: U32) -> Live & Bool:
  Live{a, ap, +best, kept} = l
  (Live{a, ap, best, kept}, (best <= least : U32))

# up to n edits. least is the soonest the apple can be
def search(n: Nat, r: Live & Bool, +m: U32, +least: U32, +seed: U32) -> List<&2, U32>:
  match n r:
    case 1n+p Tuple{l, False{}}:
      search(p, straight(attempt(l, m, seed), least), m, least, random(seed))
    case _ Tuple{l, _}:
      result(l)

def improve(n: Nat, +m: U32, +ap: U32, +least: U32, +seed: U32, +xs: List<&2, U32>) -> List<&2, U32>:
  search(n, straight(Live{load(xs), ap, ap, xs}, least), m, least, seed)

# the place of c in xs, which starts at place i
def find(xs: List<&2, U32>, +c: U32, +i: U32) -> U32:
  match xs:
    case Nil{}:
      i
    case x <> t:
      Bool.pick(U32, U32.is_eq(x, c), i, find(t, c, (i + 1 : U32)))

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
def hint(xs: List<&2, U32>, +apple: U32, last: S.Cell) -> List<&2, P.Hint>:
  match xs:
    case h <> +n <> t:
      [P.Hint{cell(n), cells(t, tip(U32.is_eq(n, apple), last))}]
    case _:
      Nil{}

# advice after up to n edits
def advise(+seed: U32, n: Nat, s: P.Player) -> List<&2, P.Hint>:
  match s:
    case P.Player{S.Playing{+head, +body, apple}, plan, patience}:
      +last = P.last(body, head)
      +xs = {code(head) <> codes(plan, code(last)) : List<&2, U32>}
      +a = code(apple)
      hint(improve(n, U32.from_nat(List.length(&2, U32, xs)), find(xs, a, 0), steps(code(head), a), seed, xs), a, last)
    case _:
      Nil{}
