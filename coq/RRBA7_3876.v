(* RRBA7_3876.v — 5 machine-checked BB(7) RRBA proofs (shard 3876) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3876_00 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LA_1RE0LE_1LC1RF_0LA0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3876_01 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LB_1LE0RF_1RD---_1LB1RG_0RF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3876_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RB0LF_1LF1RE_1RB0RD_0LE0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3876_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1RE---_1LF0RA_1LG1LB_0RE0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3876_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD0LC_0LE0RF_---1LF_1RG1LC_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
