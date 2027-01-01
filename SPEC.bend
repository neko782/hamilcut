# The rules of Snake. Nothing here knows about cycles, plans or the player:
# this file and LAWS.bend are what you read to know what is being claimed.

import Base

# A cell of the board: column x, row y, both from 0.
type Cell is Data:
  Cell{x: Nat, y: Nat}

# Playing: head first, then the body down to the tail tip, and the apple.
# Won and Dead are final.
type Game is Data:
  Playing{head: Cell, body: List<&2, Cell>, apple: Cell}
  Won{snake: List<&2, Cell>}
  Dead{}

# Cells
# -----

def same(a: Cell, b: Cell) -> Bool:
  Cell{ax, ay} = a
  Cell{bx, by} = b
  Nat.is_eq(ax, bx) && Nat.is_eq(ay, by)

# a and b differ by exactly one
def near(+a: Nat, +b: Nat) -> Bool:
  Nat.is_eq(1n+a, b) || Nat.is_eq(a, 1n+b)

# a and b share an edge
def touch(a: Cell, b: Cell) -> Bool:
  Cell{+ax, +ay} = a
  Cell{+bx, +by} = b
  (Nat.is_eq(ax, bx) && near(ay, by)) || (Nat.is_eq(ay, by) && near(ax, bx))

def on_board(w: Nat, h: Nat, c: Cell) -> Bool:
  Cell{x, y} = c
  Nat.is_lt(x, w) && Nat.is_lt(y, h)

# n, plus one when b holds
def bump(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

# how often c occurs in xs
def count(+c: Cell, xs: List<&2, Cell>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> t:
      bump(same(x, c), count(c, t))

def is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      False{}

def absent(c: Cell, xs: List<&2, Cell>) -> Bool:
  is_zero(count(c, xs))

# c is on the board and the snake is not on it
def free(w: Nat, h: Nat, +c: Cell, snake: List<&2, Cell>) -> Bool:
  on_board(w, h, c) && absent(c, snake)

# Apples
# ------

def first_free.or(c: Cell, rest: Unit -> Maybe<&2, Cell>, hit: Bool) -> Maybe<&2, Cell>:
  match hit:
    case True{}:
      Some{c}
    case False{}:
      rest(Unit{})

def first_free.then(a: Maybe<&2, Cell>, rest: Unit -> Maybe<&2, Cell>) -> Maybe<&2, Cell>:
  match a:
    case Some{c}:
      Some{c}
    case None{}:
      rest(Unit{})

# a free cell among columns 0 .. x-1 of row y
def first_free.row(x: Nat, +y: Nat, +snake: List<&2, Cell>) -> Maybe<&2, Cell>:
  match x:
    case 0n:
      None{}
    case 1n++p:
      first_free.or(Cell{p, y}, u => first_free.row(p, y, snake), absent(Cell{p, y}, snake))

# a free cell among rows 0 .. y-1
def first_free(y: Nat, +w: Nat, +snake: List<&2, Cell>) -> Maybe<&2, Cell>:
  match y:
    case 0n:
      None{}
    case 1n++q:
      first_free.then(first_free.row(w, q, snake), u => first_free(q, w, snake))

# Where the next apple goes. `pick` is the wish of whoever spawns apples: a
# free cell is always honoured, so every legal spawn can happen. A wish that is
# not free is replaced by some free cell. None when the board is full.
def spawn.if(w: Nat, h: Nat, pick: Cell, snake: List<&2, Cell>, ok: Bool) -> Maybe<&2, Cell>:
  match ok:
    case True{}:
      Some{pick}
    case False{}:
      first_free(h, w, snake)

def spawn(+w: Nat, +h: Nat, +pick: Cell, +snake: List<&2, Cell>) -> Maybe<&2, Cell>:
  spawn.if(w, h, pick, snake, free(w, h, pick, snake))

# Moving
# ------

# the snake without its tail tip
def front(body: List<&2, Cell>, head: Cell) -> List<&2, Cell>:
  match body:
    case Nil{}:
      Nil{}
    case x <> t:
      head <> front(t, x)

# what stays in place behind the new head: everything when eating, and
# everything but the tail tip otherwise
def kept(eats: Bool, head: Cell, body: List<&2, Cell>) -> List<&2, Cell>:
  match eats:
    case True{}:
      head <> body
    case False{}:
      front(body, head)

# the board after an apple is eaten; no room for another apple wins
def serve(head: Cell, body: List<&2, Cell>, next: Maybe<&2, Cell>) -> Game:
  match next:
    case Some{apple}:
      Playing{head, body, apple}
    case None{}:
      Won{head <> body}

def land(w: Nat, h: Nat, pick: Cell, +to: Cell, +body: List<&2, Cell>, apple: Cell, eats: Bool) -> Game:
  match eats:
    case True{}:
      serve(to, body, spawn(w, h, pick, to <> body))
    case False{}:
      Playing{to, body, apple}

def survive(w: Nat, h: Nat, pick: Cell, to: Cell, body: List<&2, Cell>, apple: Cell, eats: Bool, ok: Bool) -> Game:
  match ok:
    case True{}:
      land(w, h, pick, to, body, apple, eats)
    case False{}:
      Dead{}

# The head may go to a touching cell of the board that the rest of the snake
# does not occupy. Anything else dies.
def legal(w: Nat, h: Nat, head: Cell, +to: Cell, body: List<&2, Cell>) -> Bool:
  touch(head, to) && free(w, h, to, body)

# One move of the game: the head goes to `to`; `pick` is where the next apple
# should appear if this move eats.
def move(+w: Nat, +h: Nat, +to: Cell, pick: Cell, g: Game) -> Game:
  match g:
    case Playing{+head, +body, +apple}:
      +eats = same(to, apple)
      +stay = kept(eats, head, body)
      survive(w, h, pick, to, stay, apple, eats, legal(w, h, head, to, stay))
    case Won{s}:
      Won{s}
    case Dead{}:
      Dead{}

# Reading the result
# ------------------

# cells the snake covers; 0 once dead
def size(g: Game) -> Nat:
  match g:
    case Playing{head, body, apple}:
      1n+List.length(&2, Cell, body)
    case Won{s}:
      List.length(&2, Cell, s)
    case Dead{}:
      0n

def alive(g: Game) -> Bool:
  match g:
    case Dead{}:
      False{}
    case _:
      True{}

# won, and the snake really covers cell c if c is on the board
def won_over(w: Nat, h: Nat, +c: Cell, g: Game) -> Bool:
  match g:
    case Won{s}:
      Bool.not(free(w, h, c, s))
    case _:
      False{}

# the truth of b as a type: Unit when b holds, Empty when it does not
def T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p
