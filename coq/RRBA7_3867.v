(* RRBA7_3867.v — 5 machine-checked BB(7) RRBA proofs (shard 3867) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3867_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RB1LD_0RE0LG_1LG1RF_1RB0RE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3867_01 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1RD_0LG1LE_0LB0LF_1LD0RC_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3867_02 : ~halts (TM_from_str "1RB---_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG1LG_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3867_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0LG_1RF0RA_1RB0RE_1RE1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3867_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RC_0LF1LE_1LB0LC_0RB1LG_0LB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
