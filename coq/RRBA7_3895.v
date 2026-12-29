(* RRBA7_3895.v — 5 machine-checked BB(7) RRBA proofs (shard 3895) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3895_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA0RA_0RF---_1RG1LF_1RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3895_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RE0RA_0RB0LF_1LA1RC_1LA0LF_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3895_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1RB_1LA1RG_1LF1LA_0RE1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3895_03 : ~halts (TM_from_str "1RB0LE_1LB0LC_1LD0LA_1RE1RG_1RG0RF_1RC---_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3895_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LA1LF_1LB0LD_0LC0LG_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
