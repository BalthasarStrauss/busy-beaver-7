(* RRBA7_255.v — 10 machine-checked BB(7) RRBA proofs (shard 255) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_255_00 : ~halts (TM_from_str "1RB0LE_0LC0LB_1LD0RD_1RE0RA_1LB0RF_0RD0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1RE1LG_0LF1RA_0LD1LD_0LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_02 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD0LF_1LE1LC_1LA0LD_1RB0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_03 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_1LE0LF_0RB1LE_1RE1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_04 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RA_0RE0LF_0LF0RC_1LC0LG_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LA1RF_0RD1LA_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF0RD_1LB0LE_0RB1LE_1RA0LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_07 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD0RA_0LA1RE_1LC1LG_1LB0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_08 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0LE1LC_1LF1RF_0RE0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_255_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LF_1LA1LE_1LF0RG_1RC1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
