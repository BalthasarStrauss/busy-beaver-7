(* RRBA7_369.v — 14 machine-checked BB(7) RRBA proofs (shard 369) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_369_00 : ~halts (TM_from_str "1RB1RA_1LC---_0RA1LD_0RE1LG_1RD0LF_1RC0LD_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_0RD0RG_0RE1RA_1LE0LF_1LC0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_02 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RA1RE_1LF1LA_1LG0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RC0LD_1LE0RB_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD1RF_0LA0LE_---0RC_0RG1LF_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_05 : ~halts (TM_from_str "1RB1RB_0RC1RA_1LD0RA_1LE1LC_0RG0LF_1RC0LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RG_0LE0LA_0RE1LA_0RB---_1RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LD_0LE0LC_1LB1LF_1RG0RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_08 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1RE1LF_0RA---_0LB0LC_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_09 : ~halts (TM_from_str "1RB0LF_1LC0LA_1LD0RC_1RE1LG_1LA1RD_0RD1LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_10 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LB1LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RB_1LF1RE_0LC---_0LC0LG_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RE1LD_0LE---_1LF0RG_1LA0LA_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_369_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LB_1RE0LG_1LA1LB_0LE1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
