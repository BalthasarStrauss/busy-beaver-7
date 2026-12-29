(* BSIM7_327.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68726037713 ops=636834 p=12 *)
Lemma bsim_327_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1LE1RE_1RA1LG_1RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 636850). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10826778622 ops=640104 p=8 *)
Lemma bsim_327_01 : halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA1LG_1RB1RC_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 640120). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10826778622 ops=640104 p=8 *)
Lemma bsim_327_02 : halts (TM_from_str "1RB1RC_0RC0LB_1LD0RA_0LE0LA_1RB1LF_1LE1LG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 640120). vm_cast_no_check (eq_refl (Some true)). Qed.
