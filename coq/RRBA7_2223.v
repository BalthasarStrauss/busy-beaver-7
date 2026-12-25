(* RRBA7_2223.v — 5 machine-checked BB(7) RRBA proofs (shard 2223) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2223_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_---0RF_0LG0RG_1RC0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2223_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_1RD---_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2223_02 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD1RB_1RE1RF_0LF---_1LA1LF_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2223_03 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD---_0LE0RA_0LA1LF_1LD1RD_1LF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2223_04 : ~halts (TM_from_str "1RB1LA_0RC1RF_1RD---_1LE1RG_0LA0LE_1RA0RB_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
