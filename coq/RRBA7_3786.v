(* RRBA7_3786.v — 5 machine-checked BB(7) RRBA proofs (shard 3786) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3786_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_1LD0RF_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3786_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0LA_0RE0LA_0RF0RD_1LF1LB_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3786_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1RE0LG_1LE1LC_1RB0RF_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3786_03 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD0LF_1RE0RG_1RF0RB_1LA0LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3786_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LB---_1LA1LF_1LG0LA_1RG1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
