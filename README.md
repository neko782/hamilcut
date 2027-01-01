# hamilcut

A Snake player written in [Bend 2](https://github.com/bendlang/bend) that is
proven to always win without just tracing a fixed Hamiltonian cycle.

https://github.com/user-attachments/assets/f1760a01-ef41-486e-ac32-a22f850f638e

The player goes for the apple however it likes, as long as it holds a
certificate that it can still win. That is either:

- a Hamiltonian cycle that contains the whole snake as one contiguous stretch, or
- a walk to the apple that breaks no rule on the way, and such a cycle for the
  moment the snake gets there.

With a walk there need not be a cycle yet: the snake may plan to go right through
its own body, where the tail will have left by then. The certificate can change
on every move. If the snake goes too long without eating, it follows the current
certificate until it does.

## Run it

You need Bend 2 (`yay -S bend-bin` on Arch) and clang.

```sh
bend PROOF.bend                               # check every proof
bend PROOF.bend --verdict                     # again with Bend's strict kernel; needs Lean 4.34.0
bend main.bend -o hamilcut && ./hamilcut      # watch it; add a number to fix the seed
bend stats.bend -o stats && ./stats           # compare with plain cycle following
./stats 8 8 6                                 # columns, rows, log2 of the number of games
```

The window shows the snake, the apple and the certificate as a faint line, with
the way to the apple a little brighter.

It starts at full speed: as many moves per frame as the computer manages, which
is a whole game in seconds. Set the speed in moves a second with `--speed`, or
with the keys while it runs:

```sh
./hamilcut --speed 20         # 20 moves a second
./hamilcut --speed 20 7       # the same, with seed 7
```

| Key | |
| --- | --- |
| 1 to 9 | set the speed: 2 moves a second at 1, and twice as many with each key |
| 0 | full speed |
| space | pause |
| up / down | faster / slower |
| a | advisor off and on; off is plain cycle following |
| c | hide or show the certificate |
| r | new game |
| esc | quit |

## What is proven

The two claims are in [LAWS.bend](LAWS.bend), about the rules in
[SPEC.bend](SPEC.bend). Those two files are all you need to read and agree with.
`LAWS.bend` plays the game itself, by the rules, and only asks the player's code
which cell to go to, so nothing in that code can bend the rules. Both laws hold
on every board with at least 2 columns and an even number of rows (2, 4, 6, ..).

- **`always_wins`**: the player wins, whatever advice it gets and wherever the
  apples appear, and the snake ends up covering every cell. It takes at most
  `(w*h - 1) * (k + w*h)` moves, where `w` and `h` are the board's sides and `k`
  is the patience: how many moves may follow advice before the snake must head
  for the apple.
- **`program_plays`**: the program plays such a game. Whatever the seed, its
  game after any number of calls to `tick` in `run.bend` is a game by the rules
  with that many turns, so it is won in the end too.

That the snake never dies follows: a dead game stays dead, so it could not be
won later. The steps on the way there, such as that every move keeps the
certificate, are in `PROOF.bend`.

Only the opening needs an even number of rows. A board with an odd number of
rows and an even number of columns is the same board turned on its side. A board
with both sides odd has no Hamiltonian cycle, so this method cannot cover it.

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
| moves per game | 16343 | 4757 |
| moves per apple | 64.0 | 18.6 |
| most moves for one apple | 252 | 106 |
| moves that left the previous certificate | 0% | 1.7% |
| moves that reshaped the certificate | 0% | 5.1% |
| moves forced by the fallback | 0 | 0 |

Moves per apple while the snake fills each eighth of the board:

| | 1st | 2nd | 3rd | 4th | 5th | 6th | 7th | 8th |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| plain | 118.4 | 104.7 | 89.5 | 71.9 | 56.1 | 39.8 | 24.0 | 7.9 |
| advisor | 13.4 | 18.6 | 24.5 | 25.0 | 24.5 | 19.9 | 16.1 | 6.8 |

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
| `advisor.bend` | untrusted: looks for routes that reach the apple sooner |
| `run.bend` | player, advisor and random apples together |
| `main.bend`, `view.bend` | the window |
| `stats.bend` | the benchmark |
| `PROOF.bend` | the proofs, with their lemmas in `KIT`, `STEP`, `SPAWN`, `PROGRESS` and `ZIGZAG` |

Each move the advisor makes up to three searches of 3000 small random edits to
the cycle: where two steps of it run side by side, it joins them the other way.
That either turns a stretch of the cycle around, or cuts off a loop that is
merged back in elsewhere. Tail cells that will be empty in time may be used like
free ones. Edits may make the way to the apple slightly longer for a while, and
the best route found is the advice.

The player checks that route from scratch and ignores it if anything is wrong. It
plays the walk through by the rules of the game, one step at a time, and checks
the whole cycle at the end. Following the current route one step is proven to
always pass that check.

The proof counts moves. Every move that does not eat uses up patience or, once
that is out, brings the snake one step closer to the apple along its route, and no
route to an apple is longer than the board has cells. Every apple leaves one cell
less to fill.

## License

[0BSD](LICENSE): do whatever you like with it.
