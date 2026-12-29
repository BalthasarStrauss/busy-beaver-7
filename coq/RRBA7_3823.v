(* RRBA7_3823.v — 5 machine-checked BB(7) RRBA proofs (shard 3823) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3823_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LG1LE_1LB0LA_---0RE_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3823_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA0LD_1LE0LG_1LF0LC_0RB1RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3823_02 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RF_1LA1LF_1RB0RB_0LG1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3823_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD1LB_1LE0LG_1RF0RD_1LB0RA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3823_04 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LB0RD_1RE1LC_---0RF_0RG0LF_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
