(* RRBA7_3817.v — 5 machine-checked BB(7) RRBA proofs (shard 3817) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3817_00 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LD0RG_1LE0RC_1LA1RF_---0LG_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3817_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_1RG0RF_0RC0LA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3817_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RB_1LA1RG_1LF1LA_1LB1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3817_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RB_1LA1RG_1LF1LA_1RB1RA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3817_04 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD1RF_1LB0RE_1LG1RD_1RD1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
