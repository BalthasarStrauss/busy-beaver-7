(* BSIM7_9350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78642628938130 ops=41977697 p=12 *)
Lemma bsim_9350_00 : halts (TM_from_str "1RB---_1LC1RB_1RE0RD_1LF1RC_1LD1RA_0LG0LF_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41977713). vm_cast_no_check (eq_refl (Some true)). Qed.
