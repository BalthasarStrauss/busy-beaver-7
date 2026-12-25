(* RRBA7_1778.v — 5 machine-checked BB(7) RRBA proofs (shard 1778) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1778_00 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_1LE1RE_1LF0LG_1LC0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1778_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LD0LC_1RE1LC_1RF0RE_0LG1LF_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1778_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_0LE0LD_1RE0RC_0LD1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1778_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD0LB_1LA0RD_1RC1LF_1LD0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1778_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1RG_1RE0RC_1LF1RB_1LB0LF_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
