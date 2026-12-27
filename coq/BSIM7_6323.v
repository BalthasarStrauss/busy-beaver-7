(* BSIM7_6323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35745051984596 ops=30544330 p=12 *)
Lemma bsim_6323_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD1RB_1RE---_1LF1LE_1LB0LE_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30544346). vm_cast_no_check (eq_refl (Some true)). Qed.
