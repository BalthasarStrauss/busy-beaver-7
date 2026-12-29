(* RRBA7_3852.v — 5 machine-checked BB(7) RRBA proofs (shard 3852) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3852_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RF0RD_1LA0LE_1LB0RC_0RE1LG_0LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3852_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LF1LA_1RE---_0RB0RE_1RG0LA_1LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3852_02 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3852_03 : ~halts (TM_from_str "1RB0RA_1LB1RC_0RA0LD_1LC1LE_1RF0LG_0LC0RE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3852_04 : ~halts (TM_from_str "1RB0RF_0LC0LG_1LD1LC_0RE0LB_0RB1LF_1RE1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
