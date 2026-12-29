(* BSIM7_172.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12470785962 ops=479866 p=12 *)
Lemma bsim_172_00 : halts (TM_from_str "1RB---_0RC0LA_0RD1RC_1LE1RG_0LF0LE_1RG1LE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684038 ops=479866 p=12 *)
Lemma bsim_172_01 : halts (TM_from_str "1RB---_0RC0RA_0RD1RC_1LE1RF_1LF0LE_1RC0RG_1RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470785962 ops=479866 p=12 *)
Lemma bsim_172_02 : halts (TM_from_str "1RB---_0RC0RA_0RD1RC_1LE1RG_0LF0LE_1RG1LE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.
