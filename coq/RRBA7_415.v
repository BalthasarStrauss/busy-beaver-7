(* RRBA7_415.v — 5 machine-checked BB(7) RRBA proofs (shard 415) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_415_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RE_1LE1RD_0RF0LE_0LG---_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_415_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_1RG1RE_0RF0LA_1RG0RC_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_415_02 : ~halts (TM_from_str "1RB---_1LC1LB_0LE1LD_1LE0LF_0LF0RA_1RG0LC_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_415_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC1LB_0RB1LA_1RA1RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_415_04 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD1RC_0LE1LD_0RA0RE_1RG1LC_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
