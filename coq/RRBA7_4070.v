(* RRBA7_4070.v — 5 machine-checked BB(7) RRBA proofs (shard 4070) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4070_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0RB0LE_1LD0LF_0LD---_0LA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4070_01 : ~halts (TM_from_str "1RB---_1RC1LB_0LB0RD_1RE1LC_1RG0RF_0RC0LB_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4070_02 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_1RF0LE_1RD0LD_0LG0RA_0RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4070_03 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD0RB_1LA1RE_0RD0RF_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4070_04 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1LF_1RD---_0RC0RG_1LC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
