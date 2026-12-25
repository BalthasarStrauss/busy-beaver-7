(* RRBA7_823.v — 5 machine-checked BB(7) RRBA proofs (shard 823) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_823_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1LG_0LE1LG_1LF---_0LA1LB_0RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_823_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RF0LD_0LE0LG_0RB0LA_---1RA_1LD1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_823_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LE0LA_1LF---_1LA1LG_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_823_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_1LB0LD_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_823_04 : ~halts (TM_from_str "1RB0RG_0LC1LG_0LF1LD_0RE0LE_1LB1RA_0RA---_1LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
