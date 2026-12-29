(* BSIM7_11756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138706850936549 ops=28614227 p=12 *)
Lemma bsim_11756_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LA0LF_0LB0RF_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28614243). vm_cast_no_check (eq_refl (Some true)). Qed.
