(* BSIM7_4567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79960390917 ops=26636710 p=7 *)
Lemma bsim_4567_00 : halts (TM_from_str "1RB0RB_1RC0LF_1RD1RG_0LE---_1RA1LE_1LG1RD_1RA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26636726). vm_cast_no_check (eq_refl (Some true)). Qed.
