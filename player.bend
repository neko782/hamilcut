# The player. It owns a certificate, its `route`, which is one of two things:
#
#   Cycle  the cells off the snake, in an order that closes the snake into a
#          Hamiltonian cycle: head -> loop -> tail tip -> ... -> neck -> head
#   Walk   a walk that ends at the apple and is legal all the way, and the loop
#          that closes the snake into a Hamiltonian cycle once it is there
#
# On a walk there need not be a cycle yet: the walk may use cells the tail will
# have left by then. Every move comes from `step`, which takes advice from
# anyone but acts on a piece of advice only after `certified` has checked the
# route it leads to.

import Base
import ./SPEC.bend as S

# The walk goes to `next` and then along `rest`.
type Route is Data:
  Cycle{loop: List<&2, S.Cell>}
  Walk{next: S.Cell, rest: List<&2, S.Cell>, loop: List<&2, S.Cell>}

# Advice: go to `to`, and hold `route` as the certificate afterwards.
type Hint is Data:
  Hint{to: S.Cell, route: Route}

# What the outside world supplies on one move: advice for the player, best
# first, and where the next apple should go if this move eats.
type Turn is Data:
  Turn{hints: List<&2, Hint>, pick: S.Cell}

# patience: how many more moves may follow advice before the next apple
type Player is Data:
  Player{game: S.Game, route: Route, patience: Nat}

# The certificate checker
# -----------------------

# head, then xs, then end: each touches the one before
def chain(xs: List<&2, S.Cell>, +head: S.Cell, end: S.Cell) -> Bool:
  match xs:
    case Nil{}:
      S.touch(head, end)
    case +x <> t:
      S.touch(head, x) && chain(t, x, end)

# the same without an end to reach
def path(xs: List<&2, S.Cell>, +head: S.Cell) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> t:
      S.touch(head, x) && path(t, x)

def last(body: List<&2, S.Cell>, head: S.Cell) -> S.Cell:
  match body:
    case Nil{}:
      head
    case x <> t:
      last(t, x)

def all_on(+w: Nat, +h: Nat, xs: List<&2, S.Cell>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> t:
      S.on_board(w, h, x) && all_on(w, h, t)

# n, plus one when b holds
def bump(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

# how often c occurs in xs
def count(+c: S.Cell, xs: List<&2, S.Cell>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> t:
      bump(S.same(x, c), count(c, t))

# c is on the snake or on the plan, once in total
def once(+c: S.Cell, snake: List<&2, S.Cell>, plan: List<&2, S.Cell>) -> Bool:
  Nat.is_eq(Nat.add(count(c, snake), count(c, plan)), 1n)

# ... for columns 0 .. x-1 of row y
def each.row(x: Nat, +y: Nat, +snake: List<&2, S.Cell>, +plan: List<&2, S.Cell>) -> Bool:
  match x:
    case 0n:
      True{}
    case 1n++p:
      once(S.Cell{p, y}, snake, plan) && each.row(p, y, snake, plan)

# ... for rows 0 .. y-1
def each(y: Nat, +w: Nat, +snake: List<&2, S.Cell>, +plan: List<&2, S.Cell>) -> Bool:
  match y:
    case 0n:
      True{}
    case 1n++q:
      each.row(w, q, snake, plan) && each(q, w, snake, plan)

# snake and plan together are a Hamiltonian cycle of the w x h board
def cert(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +plan: List<&2, S.Cell>) -> Bool:
  path(body, head)
    && (chain(plan, head, last(body, head))
    && (each(h, w, head <> body, plan)
    && (all_on(w, h, head <> body) && all_on(w, h, plan))))

# A walk from head to x and on along xs, by the rules of the game. Only its last
# cell is the apple, and there `loop` closes the snake into a cycle.
def walk(xs: List<&2, S.Cell>, +x: S.Cell, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +loop: List<&2, S.Cell>) -> Bool:
  match xs:
    case Nil{}:
      S.same(x, apple)
        && (S.legal(w, h, head, x, head <> body)
        && cert(w, h, x, head <> body, loop))
    case y <> t:
      Bool.not(S.same(x, apple))
        && (S.legal(w, h, head, x, S.front(body, head))
        && walk(t, y, w, h, x, S.front(body, head), apple, loop))

def valid(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, route: Route) -> Bool:
  match route:
    case Cycle{loop}:
      cert(w, h, head, body, loop)
    case Walk{next, rest, loop}:
      walk(rest, next, w, h, head, body, apple, loop)

# the same for the snake that just moved to `to`. After eating only a cycle will
# do, as nobody knows where the next apple is.
def after(eats: Bool, route: Route, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +to: S.Cell) -> Bool:
  match eats route:
    case True{} Cycle{loop}:
      cert(w, h, to, head <> body, loop)
    case True{} Walk{next, rest, loop}:
      False{}
    case False{} r:
      valid(w, h, to, S.front(body, head), apple, r)

# how many cells are off the snake
def spare(route: Route) -> Nat:
  match route:
    case Cycle{loop}:
      List.length(&2, S.Cell, loop)
    case Walk{next, rest, loop}:
      1n+List.length(&2, S.Cell, loop)

# neither the walk nor the loop has more than n cells
def small(+n: Nat, route: Route) -> Bool:
  match route:
    case Cycle{loop}:
      Nat.is_le(List.length(&2, S.Cell, loop), n)
    case Walk{next, rest, loop}:
      Nat.is_le(1n+List.length(&2, S.Cell, rest), n) && Nat.is_le(List.length(&2, S.Cell, loop), n)

# Moving
# ------

# the loop after following it for one step: the first cell became the head,
# and unless the snake grew, its tail tip joins at the end
def advance(eats: Bool, t: List<&2, S.Cell>, tip: S.Cell) -> List<&2, S.Cell>:
  match eats:
    case True{}:
      t
    case False{}:
      List.append(&2, S.Cell, t, [tip])

# The next step along the certificate, always available.
def follow(+head: S.Cell, body: List<&2, S.Cell>, +apple: S.Cell, route: Route) -> Hint:
  match route:
    case Cycle{Nil{}}:
      Hint{head, Cycle{Nil{}}}
    case Cycle{+x <> t}:
      Hint{x, Cycle{advance(S.same(x, apple), t, last(body, head))}}
    case Walk{x, Nil{}, loop}:
      Hint{x, Cycle{loop}}
    case Walk{x, y <> t, loop}:
      Hint{x, Walk{y, t, loop}}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# how many cells must be off the snake after a move, if n are now
def room(eats: Bool, n: Nat) -> Nat:
  match eats:
    case True{}:
      pred(n)
    case False{}:
      n

# May we act on this hint? Only if the move is legal and the hint holds a
# certificate for the snake as it will be after it.
def certified(+w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, route: Route, hint: Hint) -> Bool:
  Hint{+to, +next} = hint
  +eats = S.same(to, apple)
  S.legal(w, h, head, to, S.kept(eats, head, body))
    && (Nat.is_eq(spare(next), room(eats, spare(route)))
    && (small(Nat.mul(h, w), next)
    && after(eats, next, w, h, head, body, apple, to)))

def choose.if(hint: Hint, rest: Unit -> Hint, ok: Bool) -> Hint:
  match ok:
    case True{}:
      hint
    case False{}:
      rest(Unit{})

# the first certified hint, or else the next step along the certificate
def choose(hints: List<&2, Hint>, +w: Nat, +h: Nat, +head: S.Cell, +body: List<&2, S.Cell>, +apple: S.Cell, +route: Route) -> Hint:
  match hints:
    case Nil{}:
      follow(head, body, apple, route)
    case +hint <> t:
      choose.if(hint, u => choose(t, w, h, head, body, apple, route),
        certified(w, h, head, body, apple, route, hint))

# out of patience: ignore all advice
def decide(patience: Nat, w: Nat, h: Nat, head: S.Cell, body: List<&2, S.Cell>, apple: S.Cell, route: Route, hints: List<&2, Hint>) -> Hint:
  match patience:
    case 0n:
      follow(head, body, apple, route)
    case 1n+p:
      choose(hints, w, h, head, body, apple, route)

# an apple restores all patience, any other move costs one
def rested(eats: Bool, +k: Nat, patience: Nat) -> Nat:
  match eats patience:
    case True{} _:
      k
    case False{} 0n:
      0n
    case False{} 1n+p:
      p

# What the player remembers between moves, and what it answers on a move: the
# cell to go to, and what to remember.
type Mind is Data:
  Mind{route: Route, patience: Nat}

type Choice is Data:
  Choice{to: S.Cell, mind: Mind}

def cell(c: Choice) -> S.Cell:
  Choice{to, mind} = c
  to

def mind(c: Choice) -> Mind:
  Choice{to, mind} = c
  mind

def answer(+k: Nat, apple: S.Cell, patience: Nat, hint: Hint) -> Choice:
  Hint{+to, next} = hint
  Choice{to, Mind{next, rested(S.same(to, apple), k, patience)}}

# The player. It only names a cell: the rules decide what comes of it. Once the
# game is over any cell will do.
def think(+w: Nat, +h: Nat, +k: Nat, hints: List<&2, Hint>, m: Mind, game: S.Game) -> Choice:
  Mind{+route, +patience} = m
  match game:
    case S.Playing{+head, +body, +apple}:
      answer(k, apple, patience, decide(patience, w, h, head, body, apple, route, hints))
    case _:
      Choice{S.Cell{0n, 0n}, Mind{route, patience}}

def moved(w: Nat, h: Nat, pick: S.Cell, game: S.Game, c: Choice) -> Player:
  Choice{to, Mind{route, patience}} = c
  Player{S.move(w, h, to, pick, game), route, patience}

# One move of the verified player. This is the function the game runs.
def step(+w: Nat, +h: Nat, +k: Nat, turn: Turn, s: Player) -> Player:
  Turn{hints, pick} = turn
  Player{+game, route, patience} = s
  moved(w, h, pick, game, think(w, h, k, hints, Mind{route, patience}, game))

def game(s: Player) -> S.Game:
  Player{g, route, patience} = s
  g
