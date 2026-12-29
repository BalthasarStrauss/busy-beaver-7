(* BSIM7_889.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905078278 ops=1547612 p=12 *)
Lemma bsim_889_00 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1LB1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905078268 ops=1547612 p=12 *)
Lemma bsim_889_01 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1LB1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905078270 ops=1547612 p=12 *)
Lemma bsim_889_02 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1LB1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
