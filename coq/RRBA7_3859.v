(* RRBA7_3859.v — 5 machine-checked BB(7) RRBA proofs (shard 3859) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3859_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_0RF0RG_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3859_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RB_0LA1RE_1LA1LE_---1RG_0RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3859_02 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LF_1LE---_1LG0RF_1RA0LD_0LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3859_03 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LG_1LE---_1LG1LF_1LA0LA_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3859_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LB1RD_0RF1LE_1RF0LE_0RC0RG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
