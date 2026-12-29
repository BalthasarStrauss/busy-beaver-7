(* RRBA7_4032.v — 5 machine-checked BB(7) RRBA proofs (shard 4032) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4032_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_0LD1RD_0RB1RE_1LA---_1LG1LA_1RC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4032_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LD_1RE1LE_1RA0RF_0RG0LD_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4032_02 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LE_1LA0LC_1RC1LC_0RF1RA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4032_03 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD0RC_1LE1RA_0LF1LE_1RA0LF_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4032_04 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0RF_1LE0LF_1RA0LF_0LB1RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
