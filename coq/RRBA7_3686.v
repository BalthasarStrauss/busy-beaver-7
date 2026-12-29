(* RRBA7_3686.v — 5 machine-checked BB(7) RRBA proofs (shard 3686) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3686_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RD_0LA0RB_0LF1LF_1LA0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3686_01 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LC_1LA0LB_1RE0RF_1LA1RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3686_02 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1LA_1LE1LD_0RF0LC_1RB1LG_1RF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3686_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE0LA_1LD0RF_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3686_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LC---_1LA1LF_1LG0LA_1RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
