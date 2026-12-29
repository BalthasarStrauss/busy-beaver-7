(* BSIM7_000.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 0) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=611314625 ops=102079 p=8 *)
Lemma bsim_000_00 : ~ halts (TM_from_str "1RB1RC_1LC1LB_1LD0RA_1RC1LE_0LF1LG_0LB1LA_0RE---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 102095). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=611329083 ops=102079 p=8 *)
Lemma bsim_000_01 : ~ halts (TM_from_str "1RB1RC_1LC1LB_1LD0RA_1RF1LE_0LF1LG_0LB1LA_0RE---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 102095). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=611314621 ops=102586 p=8 *)
Lemma bsim_000_02 : ~ halts (TM_from_str "1RB1LC_1LA0RF_0LD1LG_0LE1LF_1LB1LE_1RE1RB_0RC---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 102602). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=1224787906 ops=129784 p=4 *)
Lemma bsim_000_03 : ~ halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_0LE---") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 129800). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=813892745 ops=136882 p=6 *)
Lemma bsim_000_04 : ~ halts (TM_from_str "1RB0LB_0RC0RB_0LD0RA_1LE1LG_0LF0LC_1RA1LA_0RD---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 136898). vm_cast_no_check (eq_refl (Some false)). Qed.
