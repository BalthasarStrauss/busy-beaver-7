(* RRBA7_4155.v — 5 machine-checked BB(7) RRBA proofs (shard 4155) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4155_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD0RF_1LA0RF_0LG0LD_0RG---_1LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4155_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RF_1RA1LD_0RA1LE_1RG0LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4155_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RG_1LA1LA_1LA0LD_0RB1RE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4155_03 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LD1LB_1RE1LG_1RA0RE_0LC0RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4155_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RE---_1RF0LF_1RC0RG_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
