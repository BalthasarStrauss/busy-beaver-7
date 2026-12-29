(* RRBA7_3843.v — 5 machine-checked BB(7) RRBA proofs (shard 3843) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3843_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1RA_1RE0LB_0RF0RE_0LC0RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3843_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_1RA1RF_0LF0RB_1LC1LC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3843_02 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LA0RD_0RE0RG_1LA0LF_1RD1LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3843_03 : ~halts (TM_from_str "1RB1RG_0LC1RF_0RE0RD_0LB---_1LA0LG_1LA0RC_1RC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3843_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0RD_1LA0LE_1LB0RC_0RE1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
