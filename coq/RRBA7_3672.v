(* RRBA7_3672.v — 5 machine-checked BB(7) RRBA proofs (shard 3672) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3672_00 : ~halts (TM_from_str "1RB0RC_1LA1LG_1LE1RD_1RC0RA_0LD0LF_1LB1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3672_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD0RA_1LE0LF_0LB1LB_1LE---_0RG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3672_02 : ~halts (TM_from_str "1RB---_1LC1LB_0RF0LD_0LE1RC_0RF0LB_0LG1RF_1RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3672_03 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LE0LD_0RA0LG_1RA---_1LG1RB_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3672_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RF_1LA1LF_1LF1LA_0LG1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
