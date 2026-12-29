(* RRBA7_4006.v — 5 machine-checked BB(7) RRBA proofs (shard 4006) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4006_00 : ~halts (TM_from_str "1RB0LC_1RC0LD_0RD0RF_0LE1LG_1LA---_0RB0RG_0LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4006_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LF_0LA1RE_1LD0RF_0RG0RA_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4006_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE0LE_0LA0RG_1LD1RD_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4006_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0RE1LC_0LA0LF_1LE1LC_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4006_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LE1RD_0RB---_1RB1LF_0LB0LF_0RA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
