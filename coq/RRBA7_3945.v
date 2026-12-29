(* RRBA7_3945.v — 5 machine-checked BB(7) RRBA proofs (shard 3945) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3945_00 : ~halts (TM_from_str "1RB1LC_0LC1LF_1RG0RD_1RE---_0LB1LE_0LE0RG_1LA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3945_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LF_1LG1LE_1LB0LA_---0RE_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3945_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1LF_1RG1LE_1LB0LA_---0RE_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3945_03 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE1LF_0LA0LB_1LD0RG_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3945_04 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RD_0LA1LF_0LB1LF_0LA1RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
