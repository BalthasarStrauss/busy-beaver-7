(* BSIM7_2780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1309644199933 ops=23797438 p=8 *)
Lemma bsim_2780_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LA1LG_1RB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23797454). vm_cast_no_check (eq_refl (Some true)). Qed.
