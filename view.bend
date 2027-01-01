# The picture: the snake, the apple, and the certificate as a faint line
# underneath: the way to the apple a little brighter, and the cycle for when the
# snake is there. 16 x 16 cells of 64 pixels.

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./advisor.bend as A

# a filled rectangle inside a cell: x0 <= x < x1, y0 <= y < y1
type Box is Data:
  Box{x0: U32, y0: U32, x1: U32, y1: U32, color: U32}

# a square is one color, or has to be split
type Look is Data:
  Flat{color: U32}
  Split{}

# What is where
# -------------

# which way from a to b: right 1, left 2, down 4, up 8; 0 if they do not touch
def way(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_eq(b, (a + 1 : U32)), 1,
    Bool.pick(U32, U32.is_eq(a, (b + 1 : U32)), 2,
      Bool.pick(U32, U32.is_eq(b, (a + 64 : U32)), 4,
        Bool.pick(U32, U32.is_eq(a, (b + 64 : U32)), 8, 0))))

def first(xs: List<&2, U32>, end: U32) -> U32:
  match xs:
    case Nil{}:
      end
    case x <> t:
      x

# cell -> its ways along xs, which goes from prev to end, plus 16 times its
# place, counted from i
def ways(xs: List<&2, U32>, +prev: U32, +end: U32, +i: U32, t: A.Tree) -> A.Tree:
  match xs:
    case Nil{}:
      t
    case +x <> +r:
      ways(r, x, end, (i + 1 : U32),
        A.set(12n, t, x, ((way(x, prev) .|. way(x, first(r, end))) .|. (i * 16) : U32)))

# loop: ways along the cycle. walk: ways from the head to the apple. snake: ways along the snake, places from 1
type Scene is Data:
  Scene{loop: A.Tree, walk: A.Tree, snake: A.Tree, size: U32, apple: U32}

def scene.of(+head: U32, +body: List<&2, U32>, +cycle: List<&2, U32>, +apple: U32) -> Scene:
  Scene{ways(cycle, Maybe.default(&2, U32, List.last(&2, U32, cycle), head), head, 0, A.Tip{}),
    ways(List.take(&2, U32, cycle, 1n+U32.to_nat(A.find(cycle, apple, 0))), A.none(), A.none(), 0, A.Tip{}),
    ways(head <> body, A.none(), A.none(), 1, A.Tip{}),
    U32.from_nat(List.length(&2, U32, body)), apple}

def won(+head: U32, +body: List<&2, U32>) -> Scene:
  Scene{A.Tip{}, A.Tip{}, ways(head <> body, A.none(), A.none(), 1, A.Tip{}), U32.from_nat(List.length(&2, U32, body)), A.none()}

def scene(s: P.Player) -> Scene:
  match s:
    case P.Player{S.Playing{+head, +body, apple}, route, patience}:
      scene.of(A.code(head), A.codes(body), A.round(A.code(head), A.codes(body), route), A.code(apple))
    case P.Player{S.Won{+head <> +body}, route, patience}:
      won(A.code(head), A.codes(body))
    case _:
      Scene{A.Tip{}, A.Tip{}, A.Tip{}, 0, A.none()}

# One cell
# --------
#
# Every edge is at a multiple of 4. A picture is made of squares halved again and
# again, so odd edges would take far more of them, and drawing is most of the
# work at full speed.

def on(b: Bool, x: Box, rest: List<&2, Box>) -> List<&2, Box>:
  match b:
    case True{}:
      x <> rest
    case False{}:
      rest

def has(m: U32, bit: U32) -> Bool:
  U32.is_ne((m .&. bit : U32), 0)

# a stroke from the middle towards each way of m, with margins lo and hi
def stroke(+m: U32, +lo: U32, +hi: U32, +color: U32, rest: List<&2, Box>) -> List<&2, Box>:
  on(has(m, 1), Box{lo, lo, 64, hi, color},
    on(has(m, 2), Box{0, lo, hi, hi, color},
      on(has(m, 4), Box{lo, lo, hi, 64, color},
        on(has(m, 8), Box{lo, 0, hi, hi, color}, rest))))

# from a to b by t / n
def blend(+a: U32, +b: U32, +t: U32, +n: U32) -> U32:
  ((a * (n - t) + b * t) / n : U32)

def shade(+t: U32, +n: U32) -> U32:
  (((blend(110, 24, t, n) * 65536) + (blend(236, 112, t, n) * 256)) + blend(150, 128, t, n) : U32)

# eyes on the side away from the neck
def eyes(+m: U32, rest: List<&2, Box>) -> List<&2, Box>:
  +wide = (has(m, 4) || has(m, 8))
  +x = Bool.pick(U32, wide, 20, Bool.pick(U32, has(m, 1), 16, 40))
  +y = Bool.pick(U32, wide, Bool.pick(U32, has(m, 4), 16, 40), 20)
  +dx = Bool.pick(U32, wide, 16, 0)
  +dy = Bool.pick(U32, wide, 0, 16)
  Box{x, y, (x + 8 : U32), (y + 8 : U32), 1053720}
    <> Box{(x + dx : U32), (y + dy : U32), (x + dx + 8 : U32), (y + dy + 8 : U32), 1053720} <> rest

def face(head: Bool, m: U32, rest: List<&2, Box>) -> List<&2, Box>:
  match head:
    case True{}:
      eyes(m, rest)
    case False{}:
      rest

def snake_boxes(here: Bool, +v: U32, +n: U32, rest: List<&2, Box>) -> List<&2, Box>:
  match here:
    case True{}:
      +i = (v / 16 : U32)
      +c = shade((i - 1 : U32), U32.max(n, 1))
      face(U32.is_eq(i, 1), (v .&. 15 : U32),
        Box{12, 12, 52, 52, c} <> stroke((v .&. 15 : U32), 12, 52, c, rest))
    case False{}:
      rest

# v: the ways of a cell, or none()
def line(show: Bool, +v: U32, color: U32, rest: List<&2, Box>) -> List<&2, Box>:
  match show:
    case True{}:
      stroke(Bool.pick(U32, U32.is_eq(v, A.none()), 0, (v .&. 15 : U32)), 28, 36, color, rest)
    case False{}:
      rest

def apple_boxes(here: Bool, rest: List<&2, Box>) -> List<&2, Box>:
  match here:
    case True{}:
      Box{32, 8, 36, 20, 9127187} <> Box{20, 16, 44, 52, 15680580} <> Box{12, 24, 52, 44, 15680580} <> rest
    case False{}:
      rest

def boxes(s: Scene, +c: U32, +show: Bool) -> List<&2, Box>:
  Scene{loop, walk, snake, size, apple} = s
  +v = A.get(12n, snake, c)
  apple_boxes(U32.is_eq(c, apple),
    snake_boxes(U32.is_ne(v, A.none()), v, size, line(show, A.get(12n, walk, c), 7769258, line(show, A.get(12n, loop, c), 3951190, Nil{}))))

# Quadtrees
# ---------

def look.at(inside: Bool, outside: Bool, color: U32, rest: Unit -> Look) -> Look:
  match inside outside:
    case True{} _:
      Flat{color}
    case False{} True{}:
      rest(Unit{})
    case False{} False{}:
      Split{}

# the topmost box over the s x s square at (x, y)
def look(bs: List<&2, Box>, +x: U32, +y: U32, +s: U32) -> Look:
  match bs:
    case Nil{}:
      Flat{1316379}
    case Box{+x0, +y0, +x1, +y1, c} <> t:
      look.at((x0 <= x : U32) && ((x + s <= x1 : U32) && ((y0 <= y : U32) && (y + s <= y1 : U32))),
        (x + s <= x0 : U32) || ((x1 <= x : U32) || ((y + s <= y0 : U32) || (y1 <= y : U32))),
        c, u => look(t, x, y, s))

# a square of 2^d pixels at (x, y) of a cell
def paint.go(d: Nat, l: Look, +bs: List<&2, Box>, +x: U32, +y: U32) -> Image:
  match d l:
    case _ Flat{c}:
      Pix{c}
    case 0n Split{}:
      Pix{0}
    case 1n++p Split{}:
      +h = U32.shln(1, p)
      Qua{paint.go(p, look(bs, x, y, h), bs, x, y),
        paint.go(p, look(bs, (x + h : U32), y, h), bs, (x + h : U32), y),
        paint.go(p, look(bs, x, (y + h : U32), h), bs, x, (y + h : U32)),
        paint.go(p, look(bs, (x + h : U32), (y + h : U32), h), bs, (x + h : U32), (y + h : U32))}

def paint(+bs: List<&2, Box>) -> Image:
  paint.go(6n, look(bs, 0, 0, 64), bs, 0, 0)

# the 2^d x 2^d cells from column x, row y
def board(d: Nat, +s: Scene, +show: Bool, +x: U32, +y: U32) -> Image:
  match d:
    case 0n:
      paint(boxes(s, (x + y * 64 : U32), show))
    case 1n++p:
      +h = U32.shln(1, p)
      a b c e = board(p, s, show, x, y) board(p, s, show, (x + h : U32), y)
        board(p, s, show, x, (y + h : U32)) board(p, s, show, (x + h : U32), (y + h : U32))
      Qua{a, b, c, e}

def draw(s: P.Player, show: Bool) -> Image:
  board(4n, scene(s), show, 0, 0)
