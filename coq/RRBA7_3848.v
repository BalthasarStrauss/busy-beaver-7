(* RRBA7_3848.v — 5 machine-checked BB(7) RRBA proofs (shard 3848) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3848_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1RF1LE_0RA0LG_0RE1RE_0LD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3848_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RE_0LA0RF_0LB0LA_0RE1LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3848_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RA_0LE---_1LE0LF_1LG1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3848_03 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RC_1LD0LE_0RF1LA_1RG0RC_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3848_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LE_0RA0LC_0RE0LB_1RB1RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
