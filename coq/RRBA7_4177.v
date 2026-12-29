(* RRBA7_4177.v — 5 machine-checked BB(7) RRBA proofs (shard 4177) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4177_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0RD_---1LA_0RB0RF_0RC0RG_0LG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4177_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RE1RD_0RG0LA_1LA0LF_1LG---_0RC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4177_02 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RG_0LE0LE_1RA0LC_0RE1LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4177_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE0LG_0LA0LF_1LA---_1LA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4177_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE0LF_0LF0LA_0RA0RE_1RE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
