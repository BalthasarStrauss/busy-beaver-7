(* RRBA7_3776.v — 5 machine-checked BB(7) RRBA proofs (shard 3776) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3776_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1RE0LA_1LG1RF_1RG0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3776_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1RE1LG_0LC1RF_0LG0RB_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3776_02 : ~halts (TM_from_str "1RB1LC_1LA0RA_0RD0LF_1LF1RE_1RB0RD_0LE0LG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3776_03 : ~halts (TM_from_str "1RB1LE_1RC1RE_0LD0LF_1LF1LE_0LC0LA_0LA0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3776_04 : ~halts (TM_from_str "1RB1LF_0LC0LG_1RE0RD_1LB1RC_1LA1LD_1RE0LB_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
