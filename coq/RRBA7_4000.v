(* RRBA7_4000.v — 5 machine-checked BB(7) RRBA proofs (shard 4000) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4000_00 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RC_1RB0LE_---1LF_1LC1RD_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4000_01 : ~halts (TM_from_str "1RB---_0LC1RB_0LE1RD_1RE1LF_1LD0RG_0RB0LF_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4000_02 : ~halts (TM_from_str "1RB---_0LC1RB_1LA0RD_1RE1RF_1LC1LG_0LE1LF_0LF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4000_03 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LG_1RE0RD_0RF0RA_1RG1LD_1LC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4000_04 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RE_1LB0RE_0LF0LA_1RF1LG_1LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
