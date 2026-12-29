(* BSIM7_7845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14228333084415808 ops=495084352 p=12 *)
Lemma bsim_7845_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RG1RD_1LE1RA_---0LF_0LC0LF_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 495084368). vm_cast_no_check (eq_refl (Some true)). Qed.
