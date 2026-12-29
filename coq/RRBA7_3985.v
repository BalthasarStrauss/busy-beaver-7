(* RRBA7_3985.v — 5 machine-checked BB(7) RRBA proofs (shard 3985) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3985_00 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_1RE0RB_0RC0RD_1LG1LF_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3985_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LD_1LE0RD_0LF1LB_0RC1LA_0LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3985_02 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LA0LD_1RE0LG_1LE1LA_1RB0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3985_03 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1RD_0RB---_1RB1LF_1RE0LB_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3985_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RF1RG_1LE0RB_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
