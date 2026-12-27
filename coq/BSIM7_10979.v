(* BSIM7_10979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299616576950728 ops=46426081 p=12 *)
Lemma bsim_10979_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LA0LC_0LE0LB_1RF---_1RG0RE_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46426097). vm_cast_no_check (eq_refl (Some true)). Qed.
