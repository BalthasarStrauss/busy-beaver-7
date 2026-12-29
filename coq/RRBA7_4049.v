(* RRBA7_4049.v — 5 machine-checked BB(7) RRBA proofs (shard 4049) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4049_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LC_0RF0RB_0RB0LE_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4049_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB0RE_1LA1RF_0RG0LC_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4049_02 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD1RF_1RG0RE_1LA1RF_0RB1RD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4049_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LF1LD_1LA0RC_1LB0RD_0RD0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4049_04 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1RE_0LA0LD_0RF0RG_1RC0RB_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
