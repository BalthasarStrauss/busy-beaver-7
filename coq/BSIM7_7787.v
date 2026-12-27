(* BSIM7_7787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26733340750271 ops=30547436 p=7 *)
Lemma bsim_7787_00 : halts (TM_from_str "1RB0RA_0LC1RA_0LF1LD_0LE1LE_1LC1RC_1LA1LG_---1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30547452). vm_cast_no_check (eq_refl (Some true)). Qed.
