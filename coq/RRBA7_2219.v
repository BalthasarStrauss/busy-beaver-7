(* RRBA7_2219.v — 5 machine-checked BB(7) RRBA proofs (shard 2219) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2219_00 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD---_1LE0LD_0RE0RA_1RG1RE_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2219_01 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LG_0LA0RB_0LC1LF_0LD0LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2219_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0LG_1LE0RF_0LA0RB_0LB1LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2219_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_0RB0RF_1LA0RG_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2219_04 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RG_1LE1RA_0LF1LE_1RB1LD_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
