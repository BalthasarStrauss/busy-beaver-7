(* BSIM7_16327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80261552748174 ops=21354040 p=12 *)
Lemma bsim_16327_00 : halts (TM_from_str "1RB0LG_0LC0LE_1RA0RD_1RE---_1RF0RC_1LF0LA_0LB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21354056). vm_cast_no_check (eq_refl (Some true)). Qed.
