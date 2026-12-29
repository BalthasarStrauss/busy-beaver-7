(* BSIM7_7033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1037763941678 ops=246274179 p=6 *)
Lemma bsim_7033_00 : halts (TM_from_str "1RB---_1LC0RG_1RE0RD_0RB1LE_1RF0LE_1LD1RC_0RD1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 246274195). vm_cast_no_check (eq_refl (Some true)). Qed.
