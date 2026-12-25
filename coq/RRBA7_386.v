(* RRBA7_386.v — 17 machine-checked BB(7) RRBA proofs (shard 386) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_386_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RD1RE_1LF1RB_1RC1LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_01 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0RA---_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_02 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RC_1LA1LE_1LB1LF_1LG0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF0RA_1RC1LD_0LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_04 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD0LF_1LE1LC_1LA0LD_1RB0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE1LD_1RE0LF_1RA0RA_1RG0LC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_06 : ~halts (TM_from_str "1RB0RA_0LC1RE_1LG1LD_1RB0LF_1RA0LC_1LB1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_0RG0LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_08 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0LE_0LE0RB_1LB0LG_1RA1LC_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LD_0RA1RA_0LF1LG_0LG1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_10 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0LB_1RE1RC_1LC1LF_0LG1LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE1RF_0LA0LB_1RD0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_12 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD0RC_1LA1LF_1RC1RF_0RG0RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_13 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD0RB_1RA0LE_0RA0RB_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LA_0LD0RF_0RG1RD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_15 : ~halts (TM_from_str "1RB1LF_0LC1LB_0LA1RD_0RE---_1RF0RA_0LA1RG_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_386_16 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LC0LD_1LE1LG_1LF1LA_1RB---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
