(* RRBA7_3862.v — 5 machine-checked BB(7) RRBA proofs (shard 3862) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3862_00 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LA_1LE0RG_---1LF_1LC1LG_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3862_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RF_0RG0RD_1RD1LA_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3862_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LE0LA_0RB0LF_1LA1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3862_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD0LE_1LE1LF_1LB0LA_0LA0RF_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3862_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1RF0LA_1LD1RD_0LA0RG_1LB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
