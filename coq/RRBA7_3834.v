(* RRBA7_3834.v — 5 machine-checked BB(7) RRBA proofs (shard 3834) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3834_00 : ~halts (TM_from_str "1RB0LB_0RC1RG_1RD1RF_1LD0LE_1LF1RB_1RA0LF_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3834_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3834_02 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LG_0RB0LA_1RF0LB_---0RD_1RB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3834_03 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD1RF_1LD0LE_1LF1RB_1RA0LF_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3834_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_0LE0RG_0LA1LE_0RC0RB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
