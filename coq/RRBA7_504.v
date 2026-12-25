(* RRBA7_504.v — 11 machine-checked BB(7) RRBA proofs (shard 504) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_504_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_1RC0LG_1LC0RF_0LB1RE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_01 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0LA_1RE1LB_0RB0RF_1LC0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LA_0RF0LC_0LD0LB_1RA0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_03 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD1LG_---1LE_0RA0LF_1LA1LC_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_04 : ~halts (TM_from_str "1RB0RB_0RC1RE_1RD---_1LE1LD_1RA0LF_0LG0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_06 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RA1LD_0RA0LE_1RC0LF_1RG1LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RF_1RB1LA_1LC1LB_1RD1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC1RB_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0LA1RE_0LF1RB_1RA1LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_504_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_1RE---_1LF0RB_0RD1LA_0LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
