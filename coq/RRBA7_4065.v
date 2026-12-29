(* RRBA7_4065.v — 5 machine-checked BB(7) RRBA proofs (shard 4065) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4065_00 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD0LD_0LE0RG_1RA0LB_1LC1RC_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4065_01 : ~halts (TM_from_str "1RB1RD_0RC1RC_1LA0RF_1RF1LE_1LA0LD_0RE0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4065_02 : ~halts (TM_from_str "1RB1RE_1LC0LD_0LA1LD_0RA1LF_0RC1RA_1LG0LB_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4065_03 : ~halts (TM_from_str "1RB1RE_1RC0RB_1RD0RG_1LA---_1LF1LF_1LA0LE_0RF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4065_04 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LD1LC_1RE0LE_1LD1RA_0RD0RG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
