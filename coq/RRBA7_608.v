(* RRBA7_608.v — 18 machine-checked BB(7) RRBA proofs (shard 608) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_608_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_1RE0RD_1LF1RE_1LG0LA_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_01 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_1RF---_1RA1RA_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_02 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC1RA_---0LF_1RG0RA_1RG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LB_1LE0LC_1LF---_1LA0RA_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_04 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_0LE0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_05 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LE0RD_1RC0RF_0RA0LB_0LF1RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_06 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RC_1LG0LE_1LB1RF_0RB---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_07 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RD_1LD0LE_0LF0LD_0RG0RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_08 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0LE0LC_0LC1LF_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LE1LA_1RC1RG_1LB0RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0LA---_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_12 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LG0LD_1LA1LE_1LD0RF_0LB1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_13 : ~halts (TM_from_str "1RB1RD_1LC---_1LG1LD_1LE0RF_1RA0LC_1RD0RD_0LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_14 : ~halts (TM_from_str "1RB1LC_0RC0RD_1RD0LF_1RE1RC_1LD1RG_0RA1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_15 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LE_1LE---_0RF1LA_0RG1RF_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_16 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LD0RB_1LG1LD_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_608_17 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RC0LF_0RG1LG_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
