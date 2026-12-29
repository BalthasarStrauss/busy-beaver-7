(* BSIM7_11711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15649778651810 ops=22965336 p=12 *)
Lemma bsim_11711_00 : halts (TM_from_str "1RB0LC_1RC---_0RD1RF_0RE0RF_1LF0RB_0LG1LG_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22965352). vm_cast_no_check (eq_refl (Some true)). Qed.
