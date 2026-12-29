(* RRBA7_3662.v — 5 machine-checked BB(7) RRBA proofs (shard 3662) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3662_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LE0RA_1RC0LF_0LF1LB_1LD1LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3662_01 : ~halts (TM_from_str "1RB0LF_1LC1LE_1LD1LB_1RE1RD_0LG1LF_0LA0RD_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3662_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RA_1LE1RF_0RC0LA_---1LE_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3662_03 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_0LA0RD_1RD0LB_1RB1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3662_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LC1LA_1RA1LA_1RB0RG_1RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
