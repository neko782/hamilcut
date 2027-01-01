# Style, not safety. The advisor looks for a route that reaches the apple sooner
# and hands it to the player as a hint. Nothing in here is trusted or proven: the
# player checks every hint, and bad advice only costs style.
#
# It works on one cycle through the whole board: the head, the way to the apple,
# the rest of the loop, and the body from the tail on. The body is where it will
# be once the snake is at the apple, so tail cells that will be empty by then may
# be used like free ones. The search makes thousands of small random edits. Each
# starts from two steps of the cycle that run side by side, a-b and c-d, and joins
# them the other way, a-c and b-d:
#
#     a - b        a   b
#              =>  |   |
#     c - d        c   d
#
# If the cycle runs through both in the same direction, this turns the stretch
# between them around, and it is a cycle again. Otherwise it cuts the stretch off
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

def codes(xs: List<&2, S.Cell>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case c <> t:
      code(c) <> codes(t)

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

# One array, changed in place: the place of cell c at c, the cell at place i at
# 4096 + i, and at 8192 + c how many moves it takes the tail to leave c, or
# none() if c is free. A cell that is not on the path is at place none(). The path is the
# part of the cycle that may change; its two ends stay put.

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

def put.tail(tail: List<&2, U32>, +i: U32, a: Array<U32>) -> Array<U32>:
  match tail:
    case Nil{}:
      a
    case c <> t:
      a[(8192 + c : U32)] <- i
      put.tail(t, (i + 1 : U32), a)

# tail: the snake from its tail tip to its neck
def load(xs: List<&2, U32>, tail: List<&2, U32>) -> Array<U32>:
  put.cells(xs, 0, put.tail(tail, 1, [none() : U32*16384n]))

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

def onward(+u: U32, +lo: U32, +hi: U32) -> U32:
  Bool.pick(U32, U32.is_eq(u, hi), lo, (u + 1 : U32))

def probe.x(r: Array<U32> & U32, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  (a, x) = r
  probe.y(a[(slots() + onward(u, lo, hi) : U32)], x, side, ap, limit, lo, hi, u)

def probe(a: Array<U32>, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Probe:
  probe.x(a[(slots() + u : U32)], side, ap, limit, lo, hi, u)

# Merge the loop at the first step that allows it, from place u on, going round.
# r is the look at u on this side; n more follow.
def merge(n: Nat, r: Probe, +side: Bool, +ap: U32, +limit: U32, +lo: U32, +hi: U32, +u: U32) -> Way:
  match n r:
    case _ Probe{a, True{}, +v, +back}:
      Way{move((v > hi : U32), back, a, lo, hi, u, v), lands(ap, lo, hi, u, v, back)}
    case 1n+p Probe{a, False{}, v, back}:
      +next = Bool.pick(U32, side, onward(u, lo, hi), u)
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

# Is each of the first cells of the path empty by the time the snake gets there?
def empty.by(r: Array<U32> & U32, +i: U32) -> Array<U32> & Bool:
  (a, +j) = r
  (a, U32.is_eq(j, none()) || (j <= i : U32))

def empty.at(r: Array<U32> & U32, +i: U32) -> Array<U32> & Bool:
  (a, c) = r
  empty.by(a[(8192 + c : U32)], i)

# r is the answer so far, for the places before i; n more to go
def empty(n: Nat, r: Array<U32> & Bool, +i: U32) -> Array<U32> & Bool:
  match n r:
    case 1n+p Tuple{a, True{}}:
      empty(p, empty.at(a[(slots() + i : U32)], i), (i + 1 : U32))
    case _ r2:
      r2

# a search: the path now, and the best one so far
type Live is Type:
  Live{a: Array<U32>, ap: U32, best: U32, kept: List<&2, U32>}

def live(r: Array<U32> & List<&2, U32>, +ap: U32) -> Live:
  (a, xs) = r
  Live{a, ap, ap, xs}

def learn.if(r: Array<U32> & Bool, +m: U32, +ap: U32, best: U32, kept: List<&2, U32>) -> Live:
  match r:
    case Tuple{a, True{}}:
      live(save(U32.to_nat(m), a[(slots() + m - 1 : U32)], Nil{}), ap)
    case Tuple{a, False{}}:
      Live{a, ap, best, kept}

def learn.look(closer: Bool, a: Array<U32>, +ap: U32) -> Array<U32> & Bool:
  match closer:
    case True{}:
      empty(U32.to_nat(ap), (a, True{}), 1)
    case False{}:
      (a, False{})

# Keep the path if the apple is sooner on it and the way there is legal. Not
# sooner than in `from` moves: the body is set out for a walk that long at least.
def learn(w: Way, +m: U32, +from: U32, +best: U32, kept: List<&2, U32>) -> Live:
  Way{a, +ap} = w
  learn.if(learn.look((ap < best : U32) && (ap >= from : U32), a, ap), m, ap, best, kept)

# the best path, or Nil when it is still the one to start with
def result(l: Live) -> U32 & List<&2, U32>:
  Live{a, ap, best, kept} = l
  (best, kept)

def attempt(l: Live, +m: U32, +from: U32, +seed: U32) -> Live:
  Live{a, +ap, +best, kept} = l
  learn(edit(Way{a, ap}, (best + slack() : U32), seed, start(seed, m, ap)), m, from, best, kept)

def enough(l: Live, +from: U32) -> Live & Bool:
  Live{a, ap, +best, kept} = l
  (Live{a, ap, best, kept}, (best <= from : U32))

# up to n edits
def search(n: Nat, r: Live & Bool, +m: U32, +from: U32, +seed: U32) -> U32 & List<&2, U32>:
  match n r:
    case 1n+p Tuple{l, False{}}:
      search(p, enough(attempt(l, m, from, seed), from), m, from, random(seed))
    case _ Tuple{l, _}:
      result(l)

# Searching a position
# --------------------

# the place of c in xs, which starts at place i
def find(xs: List<&2, U32>, +c: U32, +i: U32) -> U32:
  match xs:
    case Nil{}:
      i
    case x <> t:
      Bool.pick(U32, U32.is_eq(x, c), i, find(t, c, (i + 1 : U32)))

# one more than the last place where xs and ys differ, counted from i
def settled(xs: List<&2, U32>, ys: List<&2, U32>, +i: U32, last: U32) -> U32:
  match xs ys:
    case x <> s y <> t:
      settled(s, t, (i + 1 : U32), Bool.pick(U32, U32.is_eq(x, y), last, (i + 1 : U32)))
    case _ _:
      last

# cycle: the head, the way to the apple at place ap, the rest of the loop, the
# body, and the head again. tail: the snake from its tail tip to its head. From
# place spare + order on, the cycle and the snake agree.
type Spot is Data:
  Spot{cycle: List<&2, U32>, tail: List<&2, U32>, spare: U32, order: U32, ap: U32, least: U32}

def join(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def adopt(r: U32 & List<&2, U32>, old: List<&2, U32>, +cycle: List<&2, U32>, +m: U32) -> U32 & List<&2, U32>:
  match r:
    case Tuple{best, Nil{}}:
      (best, old)
    case Tuple{best, x <> t}:
      (best, join(x <> t, List.drop(&2, U32, cycle, U32.to_nat(m))))

# search with the body set out for a walk of `from` moves; best is the result of
# earlier searches
def improve.from(n: Nat, +s: Spot, +from: U32, +seed: U32, +best: U32, old: List<&2, U32>) -> U32 & List<&2, U32>:
  Spot{+cycle, +tail, +spare, order, +ap, least} = s
  +m = (spare + from + 1 : U32)
  adopt(search(n, enough(Live{load(List.take(&2, U32, cycle, U32.to_nat(m)), tail), ap, best, Nil{}}, from), m, from, seed), old, cycle, m)

# from, as close to what we want as the position allows
def within(s: Spot, want: U32) -> U32:
  Spot{cycle, +tail, spare, order, ap, least} = s
  U32.max(order, U32.min(want, U32.from_nat(List.length(&2, U32, tail))))

def done(s: Spot, +best: U32) -> Bool:
  Spot{cycle, tail, spare, order, ap, least} = s
  (best <= least : U32)

def least_of(s: Spot) -> U32:
  Spot{cycle, tail, spare, order, ap, least} = s
  least

def halfway(s: Spot, +best: U32) -> U32:
  ((least_of(s) + best) / 2 : U32)

def nearly(s: Spot, +best: U32) -> U32:
  U32.max(least_of(s), (best - 2 : U32))

def improve.if(ok: Bool, n: Nat, +s: Spot, want: U32, +seed: U32, +best: U32, old: List<&2, U32>) -> U32 & List<&2, U32>:
  match ok:
    case True{}:
      (best, old)
    case False{}:
      improve.from(n, s, within(s, want), seed, best, old)

def improve.last(r: U32 & List<&2, U32>, n: Nat, +s: Spot, +seed: U32) -> U32 & List<&2, U32>:
  (+best, old) = r
  improve.if(done(s, best), n, s, nearly(s, best), random(random(seed)), best, old)

def improve.more(r: U32 & List<&2, U32>, +n: Nat, +s: Spot, +seed: U32) -> U32 & List<&2, U32>:
  (+best, old) = r
  improve.last(improve.if(done(s, best), n, s, halfway(s, best), random(seed), best, old), n, s, seed)

# The soonest way to the apple found, and the cycle with it. The body is set out
# for the shortest walk there could be, then for longer ones, which leave more
# room.
def improve(+n: Nat, +s: Spot, +seed: U32, +ap: U32) -> U32 & List<&2, U32>:
  improve.more(improve.if(done(s, ap), n, s, least_of(s), seed, ap, Nil{}), n, s, seed)

# Advice
# ------

def cells(xs: List<&2, U32>) -> List<&2, S.Cell>:
  match xs:
    case Nil{}:
      Nil{}
    case c <> t:
      cell(c) <> cells(t)

# walk: the way to the apple
def hint(walk: List<&2, U32>, loop: List<&2, S.Cell>) -> List<&2, P.Hint>:
  match walk:
    case Nil{}:
      Nil{}
    case x <> Nil{}:
      [P.Hint{cell(x), P.Cycle{loop}}]
    case x <> y <> t:
      [P.Hint{cell(x), P.Walk{cell(y), cells(t), loop}}]

# The way to the apple is places 1 .. best of the cycle. The loop for when the
# snake is there is the next spare - 1 cells, going round.
def advice(r: U32 & List<&2, U32>, +spare: Nat) -> List<&2, P.Hint>:
  match r:
    case Tuple{best, Nil{}}:
      Nil{}
    case Tuple{best, x <> +t}:
      +n = U32.to_nat(best)
      hint(List.take(&2, U32, t, n), cells(List.take(&2, U32, join(List.drop(&2, U32, t, n), t), P.pred(spare))))

def spot(+cycle: List<&2, U32>, +tail: List<&2, U32>, +spare: Nat, +apple: U32, +least: U32) -> Spot:
  Spot{cycle, tail, U32.from_nat(spare), settled(List.drop(&2, U32, cycle, 1n+spare), tail, 1, 1), find(cycle, apple, 0), least}

def place(s: Spot) -> U32:
  Spot{cycle, tail, spare, order, ap, least} = s
  ap

def advise.at(n: Nat, +s: Spot, +seed: U32, +spare: Nat) -> List<&2, P.Hint>:
  advice(improve(n, s, seed, place(s)), spare)

# the cells after the head along a route, and how many of the tail's cells are
# among them
def ahead(route: P.Route) -> List<&2, U32>:
  match route:
    case P.Cycle{loop}:
      codes(loop)
    case P.Walk{x, rest, loop}:
      code(x) <> join(codes(rest), codes(loop))

def passed(route: P.Route) -> Nat:
  match route:
    case P.Cycle{loop}:
      0n
    case P.Walk{x, rest, loop}:
      List.length(&2, S.Cell, rest)

# The cycle through the whole board: the head, the way to the apple, the rest of
# the loop, and the body, from the tail on, where it will be at the apple.
def round(+head: U32, body: List<&2, U32>, +route: P.Route) -> List<&2, U32>:
  +tail = List.reverse(&2, U32, body)
  List.take(&2, U32, head <> join(ahead(route), List.drop(&2, U32, tail, passed(route))),
    Nat.add(P.spare(route), 1n+List.length(&2, U32, tail)))

# advice after up to 3n edits
def advise(+seed: U32, n: Nat, s: P.Player) -> List<&2, P.Hint>:
  match s:
    case P.Player{S.Playing{+head, body, +apple}, +route, patience}:
      +h = code(head)
      +a = code(apple)
      +b = codes(body)
      +spare = P.spare(route)
      advise.at(n, spot(join(round(h, b, route), [h]), List.reverse(&2, U32, h <> b), spare, a, steps(h, a)), seed, spare)
    case _:
      Nil{}
