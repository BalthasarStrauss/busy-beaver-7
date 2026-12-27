(* BSIM7_8476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208734822974139 ops=40083245 p=12 *)
Lemma bsim_8476_00 : halts (TM_from_str "1RB0RG_0RC0LB_1RD1RF_0LE0RC_0LF1LE_1RA0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40083261). vm_cast_no_check (eq_refl (Some true)). Qed.
