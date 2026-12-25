(* RRBA7_735.v — 5 machine-checked BB(7) RRBA proofs (shard 735) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_735_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LE1LA_0RF0RB_0LC0LF_0RE0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_735_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE1LG_0LA1LC_1LC1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_735_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1RF_0LE1LA_1RA1LC_0RG---_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_735_03 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LC_0LF0RE_1LC1LE_1LA0LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_735_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD1LC_1RE1RA_1LF1RC_1LG0LF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
