(* RRBA7_603.v — 13 machine-checked BB(7) RRBA proofs (shard 603) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_603_00 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE0LG_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RD_0LA0LE_0LG1LF_1LE1LB_0LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_02 : ~halts (TM_from_str "1RB1RE_1LB1LC_0RD1LE_1LF0RC_1RD0LF_0LA0LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RA_1LE0LC_1RA0LD_1LG0RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_04 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RG0LD_1RE1LB_1RA---_1LE1LC_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_05 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RB1RA_1LE1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_06 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE0RD_1RC1RF_0RA0LB_0RG0RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RE_1LG0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LD_0RF1LG_---1RA_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1LG_1LE1RD_1LB1LF_0LA0LC_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_10 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LF1LD_0LE---_1LF0RG_1LA0LA_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_11 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA1LD_1LE0RG_0RB0RD_1LC1RE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_603_12 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LG1LD_1LE0RB_1LF1LD_1RB1LA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
