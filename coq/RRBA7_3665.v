(* RRBA7_3665.v — 5 machine-checked BB(7) RRBA proofs (shard 3665) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3665_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LC_1RA1RC_0RG0RB_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3665_01 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD0RA_1LC1LE_1LB0LE_1LD1LG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3665_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LE1LD_0LC1LF_1RF1LA_1RB---_1LG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_3665_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LD0LC_1RD1RE_1RF---_0LA0RG_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3665_04 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LD_1LE---_1LF1LB_0LG0LC_1RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
