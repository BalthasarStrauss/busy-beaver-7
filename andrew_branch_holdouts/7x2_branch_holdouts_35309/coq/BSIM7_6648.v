(* BSIM7_6648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2443691693468469 ops=173481081 p=12 *)
Lemma bsim_6648_00 : halts (TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_1RC0LF_0LG---_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 173481097). vm_cast_no_check (eq_refl (Some true)). Qed.
