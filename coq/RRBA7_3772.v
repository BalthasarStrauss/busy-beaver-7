(* RRBA7_3772.v — 5 machine-checked BB(7) RRBA proofs (shard 3772) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3772_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LB_0RF---_1LC0RB_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3772_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LB_0RF0LB_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3772_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD0RF_1LE1RC_0LA1LG_0RA1LB_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3772_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_0LD1LE_1LA---_1RF0LG_0LC1RG_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3772_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RF_1LA0RG_1LF1LA_1RC1LB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
