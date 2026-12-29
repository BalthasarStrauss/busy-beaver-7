(* RRBA7_4108.v — 5 machine-checked BB(7) RRBA proofs (shard 4108) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4108_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RG_1RF1RE_0RC1LB_0LA---_1LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4108_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1LB0LE_0RG1RF_0RD1RB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4108_02 : ~halts (TM_from_str "1RB1LC_1LC---_0LA1LD_0RE0RG_1RG1RF_0RD0RC_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4108_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1LE0LD_0LA0LA_0LG1RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4108_04 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1LE0LD_0LA0LA_1LD1RB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
