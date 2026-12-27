(* BSIM7_9470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45589231842774 ops=42555530 p=12 *)
Lemma bsim_9470_00 : halts (TM_from_str "1RB1RA_0LC0RA_1LD1LC_0LE0LG_1LF1RA_0RE---_0LB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42555546). vm_cast_no_check (eq_refl (Some true)). Qed.
