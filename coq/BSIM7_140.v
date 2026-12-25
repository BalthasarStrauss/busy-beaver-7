(* BSIM7_140.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115068689561 ops=32730255 p=12 *)
Lemma bsim_140_00 : halts (TM_from_str "1RB1LA_1RC0LE_1RD0RB_0RE0RC_1LF1RG_1LC0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32730271). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=317412335313 ops=53077465 p=12 *)
Lemma bsim_140_01 : halts (TM_from_str "1RB---_0RC0RA_1RD0RB_1RE0LB_1LF1RD_0LG0LF_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53077481). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=151257040661 ops=59558864 p=12 *)
Lemma bsim_140_02 : halts (TM_from_str "1RB1LF_0RC0RA_1LD0RA_1LE1LG_1RA1LD_1RD1RB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59558880). vm_cast_no_check (eq_refl (Some true)). Qed.
