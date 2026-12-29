(* RRBA7_4194.v — 5 machine-checked BB(7) RRBA proofs (shard 4194) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4194_00 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LA0LB_0RE0LE_1RF1RE_0LG0LE_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4194_01 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LF_1LE0RG_---1LA_1RB1LC_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4194_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_0RE0LB_0LB0RF_1RG---_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4194_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD0LF_0RD0LE_1LA1LD_---1RE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4194_04 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD0RA_1LE1LC_1LF1RF_1RC1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
