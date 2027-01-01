# Watch the verified player. Every move comes from run.bend's `tick`, the
# function LAWS.bend's `program_plays` is about.
#
#   bend main.bend -o hamilcut && ./hamilcut [--speed N] [seed]
#
# N is in moves a second, 0 for as fast as it goes, which is also the default.
#
#   1 .. 9  slow .. fast     0          as fast as it goes
#   space   pause            up, down   faster, slower
#   a       advisor on/off   c          certificate on/off
#   r       new game         esc        quit

import Base
import ./SPEC.bend as S
import ./player.bend as P
import ./run.bend as R
import ./view.bend as V

# delay: milliseconds per move, 0 for as fast as it goes. due: when the next one
# is. over: the end of this game was announced
type Show is Data:
  Show{run: R.Run, smart: Bool, loop: Bool, paused: Bool, delay: Nat, due: Nat, moves: U32, over: Bool}

# 16 x 16 cells, and one lap of patience
def new(+seed: U32, smart: Bool, loop: Bool, delay: Nat) -> Show:
  Show{R.begin(14n, 7n, 256n, seed), smart, loop, False{}, delay, 0n, 0, False{}}

def seed_of(r: R.Run) -> U32:
  R.Run{player, seed} = r
  seed

# Keys
# ----

# the delay for a key from 1 to 9: 2 moves a second, then twice as many each time
def digit(n: U32) -> Nat:
  U32.to_nat(U32.shrn(500, U32.to_nat((n - 1 : U32))))

def other(+code: U32, s: Show) -> Show:
  Show{run, smart, loop, paused, +delay, due, moves, over} = s
  Show{run, smart, loop, paused, Bool.pick(Nat, (49 <= code : U32) && (code <= 57 : U32), digit((code - 48 : U32)), delay), 0n, moves, over}

def press(code: U32, s: Show) -> Maybe<&2, Show>:
  match code s:
    case 27 _:
      None{}
    case 32 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, smart, loop, Bool.not(paused), delay, due, moves, over}}
    case 97 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, Bool.not(smart), loop, paused, delay, due, moves, over}}
    case 99 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, smart, Bool.not(loop), paused, delay, due, moves, over}}
    case 114 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{new(seed_of(run), smart, loop, delay)}
    case 63232 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, smart, loop, paused, Nat.div(delay, 2n), 0n, moves, over}}
    case 63233 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, smart, loop, paused, Nat.min(800n, Nat.max(1n, Nat.mul(delay, 2n))), due, moves, over}}
    case 48 Show{run, smart, loop, paused, delay, due, moves, over}:
      Some{Show{run, smart, loop, paused, 0n, 0n, moves, over}}
    case code2 s2:
      Some{other(code2, s2)}

def event(e: Event, s: Show) -> Maybe<&2, Show>:
  match e:
    case Key{code, True{}}:
      press(code, s)
    case Close{}:
      None{}
    case _:
      Some{s}

def events(es: List<Event>, s: Show) -> Maybe<&2, Show>:
  match es:
    case Nil{}:
      Some{s}
    case e <> t:
      Maybe.bind(&2, Show, Show, event(e, s), s2 => events(t, s2))

# Time
# ----

# When the next move is, after one that was due at `due`. Delays shorter than a
# frame, and moves that took long to think about, are caught up with, but only by
# a fifth of a second, so not after a pause.
def later(+due: Nat, +now: Nat, +delay: Nat) -> Nat:
  Nat.add(delay, Nat.max(due, Nat.sub(now, 200n)))

# one move of the verified player, or "Finish." in the console, once
def move(+now: Nat, s: Show) -> IO(Maybe<Show>):
  match s:
    case Show{R.Run{P.Player{S.Won{snake}, plan, patience}, seed}, smart, loop, paused, delay, due, +moves, False{}}:
      do IO<Maybe<Show>>:
        IO.print("Finish. " ++ U32.show(moves) ++ " moves")
        return Some{Show{R.Run{P.Player{S.Won{snake}, plan, patience}, seed}, smart, loop, paused, delay, due, moves, True{}}}
    case Show{run, smart, loop, paused, delay, due, moves, True{}}:
      IO.pure(Maybe<Show>, Some{Show{run, smart, loop, paused, delay, due, moves, True{}}})
    case Show{run, +smart, loop, paused, +delay, due, moves, over}:
      IO.pure(Maybe<Show>, Some{Show{R.tick(16n, 16n, 256n, smart, run), smart, loop, paused, delay, later(due, now, delay), (moves + 1 : U32), over}})

def ready(s: Show, +now: Nat) -> Bool:
  Show{run, smart, loop, paused, delay, due, moves, over} = s
  Bool.not(paused || over) && Nat.is_le(due, now)

# the milliseconds of a frame that may go into moves
def budget() -> Nat:
  24n

def moves.then(s: Maybe<Show>, rest: Show -> IO(Maybe<Show>)) -> IO(Maybe<Show>):
  match s:
    case Some{s}:
      rest(s)
    case None{}:
      IO.pure(Maybe<Show>, None{})

def moves.if(go: Bool, now: Nat, s: Show, rest: Show -> IO(Maybe<Show>)) -> IO(Maybe<Show>):
  match go:
    case True{}:
      IO.bind(Maybe<Show>, Maybe<Show>, move(now, s), s2 => moves.then(s2, rest))
    case False{}:
      IO.pure(Maybe<Show>, Some{s})

# As many moves as are due, until the time is `end`; n bounds them. The clock is
# read again after every move.
def moves(n: Nat, +end: Nat, +s: Show) -> IO(Maybe<Show>):
  match n:
    case 0n:
      IO.pure(Maybe<Show>, Some{s})
    case 1n+p:
      do IO<Maybe<Show>>:
        +now : Nat <- IO.now()
        moves.if(ready(s, now) && Nat.is_lt(now, end), now, s, s2 => moves(p, end, s2))

def frame(s: Maybe<&2, Show>, +now: Nat) -> IO(Maybe<Show>):
  match s:
    case None{}:
      IO.pure(Maybe<Show>, None{})
    case Some{s}:
      moves(1000n, Nat.add(now, budget()), s)

# The picture is kept and drawn again only after a move or a key: most frames
# change nothing.
type Screen is Data:
  Screen{show: Show, image: Image}

def player(r: R.Run) -> P.Player:
  R.Run{p, seed} = r
  p

def picture(s: Show) -> Image:
  Show{run, smart, loop, paused, delay, due, moves, over} = s
  V.draw(player(run), loop)

def draw(+s: Show) -> Screen:
  Screen{s, picture(s)}

def redraw(same: Bool, +s: Show, old: Image) -> Screen:
  match same:
    case True{}:
      Screen{s, old}
    case False{}:
      draw(s)

def count(s: Show) -> U32:
  Show{run, smart, loop, paused, delay, due, moves, over} = s
  moves

# rest a little when nothing moved
def rest(same: Bool) -> IO(Unit):
  match same:
    case True{}:
      IO.sleep(4)
    case False{}:
      IO.pure(Unit, Unit{})

def after(+quiet: Bool, +before: U32, old: Image, s: Maybe<Show>) -> IO(Maybe<Screen>):
  match s:
    case None{}:
      IO.pure(Maybe<Screen>, None{})
    case Some{+s2}:
      +same = U32.is_eq(before, count(s2))
      do IO<Maybe<Screen>>:
        rest(same)
        return Some{redraw(quiet && same, s2, old)}

def step(quiet: Bool, es: List<Event>, s: Screen) -> IO(Maybe<Screen>):
  Screen{+show, image} = s
  do IO<Maybe<Screen>>:
    now : Nat <- IO.now()
    next : Maybe<Show> <- frame(events(es, show), now)
    after(quiet, count(show), image, next)

def tick(es: List<Event>, s: Screen) -> IO(Maybe<Screen>):
  match es:
    case Nil{}:
      step(True{}, Nil{}, s)
    case e <> t:
      step(False{}, e <> t, s)

def view(s: Screen) -> Screen & Image:
  Screen{show, +image} = s
  (Screen{show, image}, image)

# Starting
# --------

def play(delay: Nat, +seed: U32) -> IO(Unit):
  do IO<Unit>:
    IO.print("seed " ++ U32.show(seed))
    App.run(~Screen, ~App{view, tick}, "hamilcut", 1024, 1024, draw(new(seed, True{}, True{}, delay)))

# xorshift never leaves 0
def sown(seed: U32) -> U32:
  U32.max(1, seed)

# milliseconds per move, for n moves a second.
def delay_of(+n: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(n, 0), 0n, U32.to_nat((1000 / U32.max(1, n) : U32)))

def digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      ((48 <= x : U32) && (x <= 57 : U32)) && digits(t)

# U32.read takes any characters for digits
def number(+s: String) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, digits(s), U32.read(s), None{})

def usage() -> IO(Unit):
  IO.print("usage: hamilcut [--speed N] [seed]\n  N: moves a second, 0 for as fast as it goes")

def with_seed(seed: Maybe<&2, U32>, delay: Nat) -> IO(Unit):
  match seed:
    case Some{x}:
      play(delay, sown(x))
    case None{}:
      usage()

# what is left on the command line: nothing or a seed
def start(args: List<String>, delay: Nat) -> IO(Unit):
  match args:
    case Nil{}:
      IO.bind(U32, Unit, IO.try(U32, IO.random_u32()), seed => play(delay, sown(seed)))
    case x <> Nil{}:
      with_seed(number(x), delay)
    case _:
      usage()

def with_speed(speed: Maybe<&2, U32>, args: List<String>) -> IO(Unit):
  match speed:
    case Some{n}:
      start(args, delay_of(n))
    case None{}:
      usage()

def from_args.if(speed: Bool, x: String, args: List<String>) -> IO(Unit):
  match speed args:
    case True{} n <> t:
      with_speed(number(n), t)
    case True{} Nil{}:
      usage()
    case False{} t:
      start(x <> t, 0n)

# the first argument is the program's name
def from_args(args: List<String>) -> IO(Unit):
  match args:
    case _ <> +x <> t:
      from_args.if(String.eq(x, "--speed"), x, t)
    case _:
      start(Nil{}, 0n)

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), from_args)
