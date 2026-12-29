(* RRBA7_4021.v — 5 machine-checked BB(7) RRBA proofs (shard 4021) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4021_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LB_1RA1RB_0LE0RA_0LD0RG_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4021_01 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LB1RC_1RA0LG_1RC1RG_1RE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4021_02 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0RD_0LE---_1RB1LF_1RA0LG_1LE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4021_03 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1LC_0RA1LE_1RD0LC_0RG0RB_0LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4021_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_0LE1RB_1RA---_1RG0RB_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
