(* RRBA7_3793.v — 5 machine-checked BB(7) RRBA proofs (shard 3793) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3793_00 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_0RC0RF_0LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3793_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE0LG_1LG1RF_1RB0RE_0LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3793_02 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LD_1LE0LC_1RF1RC_1RA0RF_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3793_03 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LB_0LE---_1RA1LE_1RG0RA_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3793_04 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LB1LE_0RC1RF_0LF0LE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
