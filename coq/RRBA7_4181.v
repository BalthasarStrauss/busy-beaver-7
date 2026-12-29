(* RRBA7_4181.v — 5 machine-checked BB(7) RRBA proofs (shard 4181) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4181_00 : ~halts (TM_from_str "1RB0LE_1RC---_0RD1LF_1LE0RG_1RC1RF_0LC0LG_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4181_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_0LA0LE_0RG0RF_1LD---_1LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4181_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LA0RD_1RE---_1LA0RC_1LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4181_03 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1LD_1RE0LC_1RF0RE_1LB1LG_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4181_04 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RB1RD_---1RE_0RF0RB_1LE0LG_1LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
