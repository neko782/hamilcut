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

# c is not among xs
def absent(+c: Cell, xs: List<&2, Cell>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> t:
      Bool.not(same(x, c)) && absent(c, t)

# c is on the board and the snake is not on it
def free(w: Nat, h: Nat, +c: Cell, snake: List<&2, Cell>) -> Bool:
  on_board(w, h, c) && absent(c, snake)

# Apples
# ------

# a free cell among columns 0 .. x-1 of row y, or `rest` when there is none
def first_free.row(x: Nat, +y: Nat, +snake: List<&2, Cell>, rest: Maybe<&2, Cell>) -> Maybe<&2, Cell>:
  match x:
    case 0n:
      rest
    case 1n++p:
      Bool.pick(Maybe<&2, Cell>, absent(Cell{p, y}, snake), Some{Cell{p, y}}, first_free.row(p, y, snake, rest))

# a free cell among rows 0 .. y-1, or None when there is none
def first_free(y: Nat, +w: Nat, +snake: List<&2, Cell>) -> Maybe<&2, Cell>:
  match y:
    case 0n:
      None{}
    case 1n++q:
      first_free.row(w, q, snake, first_free(q, w, snake))

# Where the next apple goes: to `pick`, the wish of whoever places apples, if
# that cell is free, and to some other free cell if not. None on a full board.
def spawn(+w: Nat, +h: Nat, +pick: Cell, +snake: List<&2, Cell>) -> Maybe<&2, Cell>:
  Bool.pick(Maybe<&2, Cell>, free(w, h, pick, snake), Some{pick}, first_free(h, w, snake))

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

# the game after a legal move
def land(w: Nat, h: Nat, pick: Cell, +to: Cell, +body: List<&2, Cell>, apple: Cell, eats: Bool) -> Game:
  match eats:
    case True{}:
      serve(to, body, spawn(w, h, pick, to <> body))
    case False{}:
      Playing{to, body, apple}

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
      Bool.pick(Game, legal(w, h, head, to, stay), land(w, h, pick, to, stay, apple, eats), Dead{})
    case Won{s}:
      Won{s}
    case Dead{}:
      Dead{}

# The opening: a snake of one cell in the corner, and the first apple.
def start(+w: Nat, +h: Nat, +pick: Cell) -> Game:
  serve(Cell{0n, 0n}, Nil{}, spawn(w, h, pick, [Cell{0n, 0n}]))

# Reading the result
# ------------------

# won, and the snake covers cell c if c is on the board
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
