(* BSIM7_13530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46113585668377 ops=25608607 p=10 *)
Lemma bsim_13530_00 : halts (TM_from_str "1RB1RD_1LC0RA_1RC1RD_1LE0RB_1LF0LE_0LA1LG_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25608623). vm_cast_no_check (eq_refl (Some true)). Qed.
