(* RRBA7_593.v — 5 machine-checked BB(7) RRBA proofs (shard 593) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_593_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RF0RA_1LE0LG_1LA---_0RD1RF_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_593_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD0LC_0RE0RB_1LF1RG_1RA0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_593_02 : ~halts (TM_from_str "1RB1LE_1LC1LA_---0LD_1RD1LB_1RF0LG_0RF0RA_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_593_03 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LD0RE_---1LB_1RG1RF_1RA0RC_0LG1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_593_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RA0LE_1LF---_1RB0LG_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
