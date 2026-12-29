(* RRBA7_4136.v — 5 machine-checked BB(7) RRBA proofs (shard 4136) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4136_00 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LG0RD_0LE1RE_0LB0RA_1LE0RE_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4136_01 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0LB_1RE1RB_---0RF_1RB0RA_0LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4136_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1RG1LE_1LB0LA_---1RB_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4136_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RD_0LA0RG_0LF1LF_1LA0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4136_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RG_0LA---_0LF0LB_1LA0LD_0RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
