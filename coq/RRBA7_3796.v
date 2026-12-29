(* RRBA7_3796.v — 5 machine-checked BB(7) RRBA proofs (shard 3796) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3796_00 : ~halts (TM_from_str "1RB1LE_1RC---_0RD1RC_1RE1RF_0LA0LF_1RG0RB_1LG0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3796_01 : ~halts (TM_from_str "1RB1RB_1RC1RE_0RD0RA_1LD0RE_1RA0LF_1LG---_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3796_02 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LA_1RE1RA_0LE1RF_1LD0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3796_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LG_1LF1LE_0LC---_0LA0LG_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3796_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_1RA1RF_0LF0RB_0LB1LC_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
