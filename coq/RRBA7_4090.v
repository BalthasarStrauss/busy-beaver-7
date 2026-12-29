(* RRBA7_4090.v — 5 machine-checked BB(7) RRBA proofs (shard 4090) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4090_00 : ~halts (TM_from_str "1RB---_0LC1LF_0RG0LD_1LE1RC_0RB0LB_1LG0LA_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4090_01 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RB_1RE1LG_1LF0LD_0LB1LE_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4090_02 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RF_1LE0RA_1RG0LF_0RG0LF_0LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4090_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RE_1RE0LE_0RF0LC_1LC1RG_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4090_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RA_0LE0RG_0RF0LF_1RG0LB_1LB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
