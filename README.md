# ouroboros

A Snake player written in [Bend 2](https://github.com/bendlang/bend) that is
proven to always win without just tracing a fixed Hamiltonian cycle.

The player goes for the apple however it likes. A move is only allowed if some
Hamiltonian cycle still contains the whole snake as one contiguous stretch.
That cycle is a safety certificate, not a route, and can change on every move.
If the snake goes too long without eating, it follows the current certificate
until it does.

## Run it

You need Bend 2 (`yay -S bend-bin` on Arch) and clang.

```sh
bend PROOF.bend                               # check every proof
bend PROOF.bend --verdict                     # again with Bend's strict kernel; needs Lean 4.34.0
bend main.bend -o ouroboros && ./ouroboros    # watch it; add a number to fix the seed
bend stats.bend -o stats && ./stats           # compare with plain cycle following
./stats 8 8 6                                 # columns, rows, log2 of the number of games
```

The window shows the snake, the apple and the certificate as a faint line.

| Key | |
| --- | --- |
| space | pause |
| up / down | faster / slower |
| a | advisor off and on; off is plain cycle following |
| c | hide or show the certificate |
| r | new game |
| esc | quit |

## What is proven

The claims are in [LAWS.bend](LAWS.bend), about the rules in
[SPEC.bend](SPEC.bend). Those two files are what you need to read and agree
with. `w` and `h` are the board's sides, and `k` is the patience: how many moves
may follow advice before the snake must head for the apple.

- **`always_wins`**: on every board with at least 2 columns and an even number
  of rows (2, 4, 6, ..), after `(w*h - 1) * (k + w*h)` moves or more, the game
  is won and the snake covers every cell. This holds for every `k`, and for
  every opponent that picks both the advice and the apples, even one that reacts
  to the state of the game.
- **`the_game_wins`**: the same for the program itself. Calling `tick` in
  `run.bend`, as the window and the benchmark do, wins from every seed.
- **`start_sound`**, **`step_sound`**: the certificate holds at the start and
  after every step.
- **`step_survives`**: no step dies.
- **`apple_in_time`**: from any sound state, the snake grows or wins within
  `k + w*h` moves.
- **`spawn_is_free_choice`**, **`spawn_is_legal`**: apples may appear on any
  free cell, and never anywhere else.

Everything about steps, apples and spawns holds on any board size, given a sound
state. Only the opening needs an even number of rows. A board with an odd number of rows and an even
number of columns is the same board turned on its side. A board with both sides
odd has no Hamiltonian cycle, so this method cannot cover it.

No `@unsafe`, `def f?` or axiom is used anywhere.

## What is not proven

- That the play is any good. The advisor (`advisor.bend`) is untrusted, and the
  numbers below are measurements.
- That the window draws the game correctly, or that Bend's compiler is correct.
- That apples are evenly distributed. `run.bend` is written to draw them
  uniformly from the free cells.

## Is it boring?

16 x 16 board, 32 games each, same seeds (`./stats 16 16 5`):

| | plain cycle following | with the advisor |
| --- | --- | --- |
| games won | 32 of 32 | 32 of 32 |
| moves per game | 16295 | 6144 |
| moves per apple | 63.9 | 24.0 |
| most moves for one apple | 251 | 149 |
| moves that left the previous certificate | 0% | 2.5% |
| moves that reshaped the certificate | 0% | 52.2% |
| moves forced by the fallback | 0 | 0 |

Moves per apple while the snake fills each eighth of the board:

| | 1st | 2nd | 3rd | 4th | 5th | 6th | 7th | 8th |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| plain | 117.7 | 101.1 | 88.9 | 71.9 | 57.0 | 41.1 | 24.9 | 8.2 |
| advisor | 21.7 | 25.7 | 31.9 | 33.1 | 29.9 | 25.2 | 17.4 | 7.5 |

"Left" counts moves that went to a different cell than the certificate of the
move before. It is low because one change usually redraws the whole way to the
apple, and the snake then walks it. By the last eighth there is little room
left, and both players mostly chase their tail.

## How it works

| File | |
| --- | --- |
| `SPEC.bend` | the rules of Snake |
| `LAWS.bend` | the claims |
| `player.bend` | the certificate checker and the verified `step` |
| `board.bend` | the opening position and its zigzag cycle |
| `advisor.bend` | untrusted: looks for cycles that reach the apple sooner |
| `run.bend` | player, advisor and random apples together |
| `main.bend`, `view.bend` | the window |
| `stats.bend` | the benchmark |
| `PROOF.bend` | the proofs, with their lemmas in `KIT`, `STEP`, `SPAWN`, `PROGRESS` and `ZIGZAG` |

Each move the advisor cuts a loop out of the cycle before the apple and merges
it back in after the apple, as long as that gets the snake there sooner. The
player checks the resulting cycle from scratch and ignores it if anything is
wrong. Following the current cycle one step is proven to always pass that check.

The proof counts moves. Patience plus the length of the plan, or the distance to
the apple once patience is out, drops with every move that does not eat. Every
apple shortens the plan by one cell.
