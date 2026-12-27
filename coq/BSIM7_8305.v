(* BSIM7_8305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=242210649790 ops=39053360 p=12 *)
Lemma bsim_8305_00 : halts (TM_from_str "1RB1LB_1LA1LC_1RG0LD_1LE0RG_1RF0LG_---1RE_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39053376). vm_cast_no_check (eq_refl (Some true)). Qed.
