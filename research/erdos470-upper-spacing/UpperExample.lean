import Mathlib

/-! A concrete prime pair on the upper branch at t = 2. -/

namespace UpperExample

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_173273 : Nat.Prime 173273 := by
  apply lucas_primality _ 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 173273 - 1 = 2 ^ 3 * 11 ^ 2 * 179 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
    · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 179 := ((Nat.dvd_prime (by norm_num : Nat.Prime 179)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_235013 : Nat.Prime 235013 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 235013 - 1 = 2 ^ 2 * 41 * 1433 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
    · have e : q = 41 := ((Nat.dvd_prime (by norm_num : Nat.Prime 41)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 1433 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1433)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_346547 : Nat.Prime 346547 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 346547 - 1 = 2 * 173273 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide
  · have e : q = 173273 := ((Nat.dvd_prime prime_173273).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_1604461 : Nat.Prime 1604461 := by
  apply lucas_primality _ 6 (by reduce_mod_char)
  intro q hq hd
  rw [show 1604461 - 1 = 2 ^ 2 * 3 * 5 * 11 ^ 2 * 13 * 17 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
          · have e : q = 3 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 17 := ((Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_61772519 : Nat.Prime 61772519 := by
  apply lucas_primality _ 7 (by reduce_mod_char)
  intro q hq hd
  rw [show 61772519 - 1 = 2 * 2237 * 13807 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
    · have e : q = 2237 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2237)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 13807 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13807)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_292039133 : Nat.Prime 292039133 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 292039133 - 1 = 2 ^ 2 * 7 * 11 * 227 * 4177 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
        · have e : q = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 227 := ((Nat.dvd_prime (by norm_num : Nat.Prime 227)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 4177 := ((Nat.dvd_prime (by norm_num : Nat.Prime 4177)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_1718381531 : Nat.Prime 1718381531 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 1718381531 - 1 = 2 * 5 * 2053 * 83701 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
      · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 2053 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2053)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 83701 := ((Nat.dvd_prime (by norm_num : Nat.Prime 83701)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_23452867817 : Nat.Prime 23452867817 := by
  apply lucas_primality _ 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 23452867817 - 1 = 2 ^ 3 * 7 * 19 * 811 * 27179 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
        · have e : q = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 19 := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 811 := ((Nat.dvd_prime (by norm_num : Nat.Prime 811)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 27179 := ((Nat.dvd_prime (by norm_num : Nat.Prime 27179)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_147771801299 : Nat.Prime 147771801299 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 147771801299 - 1 = 2 * 11 * 23 * 292039133 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
      · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 23 := ((Nat.dvd_prime (by norm_num : Nat.Prime 23)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 292039133 := ((Nat.dvd_prime prime_292039133).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_6681704933711 : Nat.Prime 6681704933711 := by
  apply lucas_primality _ 13 (by reduce_mod_char)
  intro q hq hd
  rw [show 6681704933711 - 1 = 2 * 5 * 37 * 1171 * 1489 * 10357 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
          · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 37 := ((Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 1171 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1171)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 1489 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1489)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 10357 := ((Nat.dvd_prime (by norm_num : Nat.Prime 10357)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_23347944605243 : Nat.Prime 23347944605243 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 23347944605243 - 1 = 2 * 79 * 147771801299 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
    · have e : q = 79 := ((Nat.dvd_prime (by norm_num : Nat.Prime 79)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 147771801299 := ((Nat.dvd_prime prime_147771801299).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_62991841924937 : Nat.Prime 62991841924937 := by
  apply lucas_primality _ 3 (by reduce_mod_char)
  intro q hq hd
  rw [show 62991841924937 - 1 = 2 ^ 3 * 10007 * 20107 * 39133 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
      · have e : q = 10007 := ((Nat.dvd_prime (by norm_num : Nat.Prime 10007)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 20107 := ((Nat.dvd_prime (by norm_num : Nat.Prime 20107)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 39133 := ((Nat.dvd_prime (by norm_num : Nat.Prime 39133)).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_5669265773244331 : Nat.Prime 5669265773244331 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 5669265773244331 - 1 = 2 * 3 ^ 2 * 5 * 62991841924937 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
      · have e : q = 3 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 62991841924937 := ((Nat.dvd_prime prime_62991841924937).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_3349493512841550163 : Nat.Prime 3349493512841550163 := by
  apply lucas_primality _ 2 (by reduce_mod_char)
  intro q hq hd
  rw [show 3349493512841550163 - 1 = 2 * 3 * 11 * 467 * 63241 * 1718381531 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
          · have e : q = 3 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 467 := ((Nat.dvd_prime (by norm_num : Nat.Prime 467)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 63241 := ((Nat.dvd_prime (by norm_num : Nat.Prime 63241)).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 1718381531 := ((Nat.dvd_prime prime_1718381531).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_542824169091970051103348833785954241 : Nat.Prime 542824169091970051103348833785954241 := by
  apply lucas_primality _ 23 (by reduce_mod_char)
  intro q hq hd
  rw [show 542824169091970051103348833785954241 - 1 = 2 ^ 6 * 3 * 5 * 7 * 11 * 643 * 32611 * 61772519 * 5669265773244331 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · rcases hq.dvd_mul.mp h with h | h
            · rcases hq.dvd_mul.mp h with h | h
              · rcases hq.dvd_mul.mp h with h | h
                · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
                  subst q
                  reduce_mod_char; decide
                · have e : q = 3 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h).resolve_left hq.ne_one
                  subst q
                  reduce_mod_char; decide
              · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
                subst q
                reduce_mod_char; decide
            · have e : q = 7 := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h).resolve_left hq.ne_one
              subst q
              reduce_mod_char; decide
          · have e : q = 11 := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 643 := ((Nat.dvd_prime (by norm_num : Nat.Prime 643)).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 32611 := ((Nat.dvd_prime (by norm_num : Nat.Prime 32611)).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 61772519 := ((Nat.dvd_prime prime_61772519).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 5669265773244331 := ((Nat.dvd_prime prime_5669265773244331).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_1532495540865888859687575022935164684941022525530523041 : Nat.Prime 1532495540865888859687575022935164684941022525530523041 := by
  apply lucas_primality _ 19 (by reduce_mod_char)
  intro q hq hd
  rw [show 1532495540865888859687575022935164684941022525530523041 - 1 = 2 ^ 5 * 3 ^ 3 * 5 * 823 * 235013 * 23452867817 * 23347944605243 * 3349493512841550163 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · rcases hq.dvd_mul.mp h with h | h
            · rcases hq.dvd_mul.mp h with h | h
              · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
                subst q
                reduce_mod_char; decide
              · have e : q = 3 := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
                subst q
                reduce_mod_char; decide
            · have e : q = 5 := ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h).resolve_left hq.ne_one
              subst q
              reduce_mod_char; decide
          · have e : q = 823 := ((Nat.dvd_prime (by norm_num : Nat.Prime 823)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 235013 := ((Nat.dvd_prime prime_235013).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 23452867817 := ((Nat.dvd_prime prime_23452867817).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 23347944605243 := ((Nat.dvd_prime prime_23347944605243).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 3349493512841550163 := ((Nat.dvd_prime prime_3349493512841550163).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem prime_1766847064778464577179799402147097590982151128579378848217880226514069239 : Nat.Prime 1766847064778464577179799402147097590982151128579378848217880226514069239 := by
  apply lucas_primality _ 19 (by reduce_mod_char)
  intro q hq hd
  rw [show 1766847064778464577179799402147097590982151128579378848217880226514069239 - 1 = 2 * 13 ^ 2 * 313 * 1021 * 8111 * 346547 * 1604461 * 6681704933711 * 542824169091970051103348833785954241 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · rcases hq.dvd_mul.mp h with h | h
            · rcases hq.dvd_mul.mp h with h | h
              · rcases hq.dvd_mul.mp h with h | h
                · have e : q = 2 := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp h).resolve_left hq.ne_one
                  subst q
                  reduce_mod_char; decide
                · have e : q = 13 := ((Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one
                  subst q
                  reduce_mod_char; decide
              · have e : q = 313 := ((Nat.dvd_prime (by norm_num : Nat.Prime 313)).mp h).resolve_left hq.ne_one
                subst q
                reduce_mod_char; decide
            · have e : q = 1021 := ((Nat.dvd_prime (by norm_num : Nat.Prime 1021)).mp h).resolve_left hq.ne_one
              subst q
              reduce_mod_char; decide
          · have e : q = 8111 := ((Nat.dvd_prime (by norm_num : Nat.Prime 8111)).mp h).resolve_left hq.ne_one
            subst q
            reduce_mod_char; decide
        · have e : q = 346547 := ((Nat.dvd_prime prime_346547).mp h).resolve_left hq.ne_one
          subst q
          reduce_mod_char; decide
      · have e : q = 1604461 := ((Nat.dvd_prime prime_1604461).mp h).resolve_left hq.ne_one
        subst q
        reduce_mod_char; decide
    · have e : q = 6681704933711 := ((Nat.dvd_prime prime_6681704933711).mp h).resolve_left hq.ne_one
      subst q
      reduce_mod_char; decide
  · have e : q = 542824169091970051103348833785954241 := ((Nat.dvd_prime prime_542824169091970051103348833785954241).mp h).resolve_left hq.ne_one
    subst q
    reduce_mod_char; decide

set_option maxRecDepth 8000 in
theorem example_pair :
    let z := (2 : ℕ)^20
    let x := z^3
    let c : ℕ := 52363
    let P := x^3+x^2+c^3+c^2-((c+1)*x+c)
    let Q := (x+c)*(P+1)+1
    3 ≤ c ∧ c < z ∧ c % 462 = 157 ∧ c^3+3 ≤ x+c ∧
    P+(c+1)*x+c = x^3+x^2+c^3+c^2 ∧ P.Prime ∧ Q.Prime := by
  intro z x c P Q
  refine ⟨by decide +revert, by decide +revert, by decide +revert, by decide +revert,
    by decide +revert, ?_, ?_⟩
  · rw [show P = 1532495540865888859687575022935164684941022525530523041 by decide +revert]; exact prime_1532495540865888859687575022935164684941022525530523041
  · rw [show Q = 1766847064778464577179799402147097590982151128579378848217880226514069239 by decide +revert]; exact prime_1766847064778464577179799402147097590982151128579378848217880226514069239

end UpperExample
