(* RRBA7_3643.v — 5 machine-checked BB(7) RRBA proofs (shard 3643) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3643_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LG_1LA0RC_1LF0RC_1LC0LA_0LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3643_01 : ~halts (TM_from_str "1RB0RD_0LC0LD_1RF0LD_1LE0RC_1LB1LG_0RA0RC_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3643_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE0LG_1LA1LF_0LD---_1LF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3643_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LG_1LE1LG_1LA1LF_1RD---_0RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3643_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE0LG_1LA1LF_1RC---_1LE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
