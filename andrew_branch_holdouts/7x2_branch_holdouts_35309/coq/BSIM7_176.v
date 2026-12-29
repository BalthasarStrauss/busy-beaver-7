(* BSIM7_176.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12470684038 ops=479866 p=12 *)
Lemma bsim_176_00 : halts (TM_from_str "1RB0LD_0RC1RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684038 ops=479866 p=12 *)
Lemma bsim_176_01 : halts (TM_from_str "1RB0LG_0RC0LG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684038 ops=479866 p=12 *)
Lemma bsim_176_02 : halts (TM_from_str "1RB0LG_0RC0RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.
