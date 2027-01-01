# What is claimed about the player. SPEC.bend has the rules of the game and
# player.bend the code; PROOF.bend proves every law here.
#
#   bend PROOF.bend

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./board.bend as B
import ./run.bend as R

# The invariant
# -------------
# While playing, the route is a certificate and the apple is on a free cell. The
# certificate closes the snake into a Hamiltonian cycle, either now or after a
# legal walk to the apple. A won game has no free cell. A dead one is not sound.

def sound(+w: Nat, +h: Nat, k: Nat, s: P.Player) -> Bool:
  P.Player{game, +route, patience} = s
  match game:
    case S.Playing{+head, +body, +apple}:
      P.valid(w, h, head, body, apple, route)
        && (S.free(w, h, apple, head <> body)
        && (Nat.is_le(patience, k)
        && P.small(Nat.mul(h, w), route)))
    case S.Won{snake}:
      Maybe.is_none(&2, S.Cell, S.first_free(h, w, snake))
    case S.Dead{}:
      False{}

# moves any single apple can take: k free ones, then at most one lap
def per_apple(w: Nat, h: Nat, k: Nat) -> Nat:
  Nat.add(k, Nat.mul(h, w))

# moves a whole game can take: one apple for every cell but the first
def per_game(+w: Nat, +h: Nat, k: Nat) -> Nat:
  Nat.mul(S.pred(Nat.mul(h, w)), per_apple(w, h, k))

# won already, or longer than n
def fed(n: Nat, g: S.Game) -> Bool:
  match g:
    case S.Won{s}:
      True{}
    case S.Playing{head, body, apple}:
      Nat.is_lt(n, 1n+List.length(&2, S.Cell, body))
    case S.Dead{}:
      False{}

# The rules mean what they should
# -------------------------------

# LAW: whoever spawns apples may choose any free cell
law spawn_is_free_choice:
  for +w: Nat
  for +h: Nat
  for +pick: S.Cell
  for +snake: List<&2, S.Cell>
  for ok: S.T(S.free(w, h, pick, snake))
  {S.spawn(w, h, pick, snake) == Some{pick} : Maybe<&2, S.Cell>}

# LAW: apples only ever appear on free cells
law spawn_is_legal:
  for +w: Nat
  for +h: Nat
  for +pick: S.Cell
  for +snake: List<&2, S.Cell>
  for +apple: S.Cell
  for e: {S.spawn(w, h, pick, snake) == Some{apple} : Maybe<&2, S.Cell>}
  S.T(S.free(w, h, apple, snake))

# The player, on any board, from any sound state
# ----------------------------------------------

# LAW: the opening is sound, on every board with 2+a columns and 2+2b rows
law start_sound:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for +pick: S.Cell
  S.T(sound(B.width(a), B.height(b), k, B.start(a, b, k, pick)))

# LAW: whatever the advice and the apple, a step keeps the state sound
law step_sound:
  for +w: Nat
  for +h: Nat
  for +k: Nat
  for +turn: P.Turn
  for +s: P.Player
  for +ok: S.T(sound(w, h, k, s))
  S.T(sound(w, h, k, P.step(w, h, k, turn, s)))

# LAW: no step dies
law step_survives:
  for +w: Nat
  for +h: Nat
  for +k: Nat
  for +turn: P.Turn
  for +s: P.Player
  for +ok: S.T(sound(w, h, k, s))
  S.T(S.alive(P.game(P.step(w, h, k, turn, s))))

# LAW: within k + w*h moves the snake eats, so it is longer or has won
law apple_in_time:
  for +w: Nat
  for +h: Nat
  for +k: Nat
  for +s: P.Player
  for world: P.World(per_apple(w, h, k))
  for +ok: S.T(sound(w, h, k, s))
  S.T(fed(S.size(P.game(s)), P.game(P.play(per_apple(w, h, k), w, h, k, world, s))))

# The main theorem
# ----------------

# LAW: on every board with 2+a columns and 2+2b rows, for every opponent
# (any advice, any apples), after (w*h - 1) * (k + w*h) moves or more the game
# is won, and the snake covers every cell c of the board
law always_wins:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for +pick: S.Cell
  for +n: Nat
  for enough: S.T(Nat.is_le(per_game(B.width(a), B.height(b), k), n))
  for world: P.World(n)
  for +c: S.Cell
  S.T(S.won_over(B.width(a), B.height(b), c,
    P.game(P.play(n, B.width(a), B.height(b), k, world, B.start(a, b, k, pick)))))

# The game you watch
# ------------------

# LAW: the program itself: calling run.bend's `tick`, as the window and the
# benchmark do, wins from every seed, with the advisor or without it
law the_game_wins:
  for +a: Nat
  for +b: Nat
  for +k: Nat
  for +smart: Bool
  for +seed: U32
  for +n: Nat
  for enough: S.T(Nat.is_le(per_game(B.width(a), B.height(b), k), n))
  for +c: S.Cell
  S.T(S.won_over(B.width(a), B.height(b), c,
    R.game(R.ticks(n, B.width(a), B.height(b), k, smart, R.begin(a, b, k, seed)))))
