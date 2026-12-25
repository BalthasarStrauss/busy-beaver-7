(* RRBA7_1888.v — 20 machine-checked BB(7) RRBA proofs (shard 1888) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1888_00 : ~halts (TM_from_str "1RB---_1LC1RE_1LA1LD_0RD0RB_1LF0RE_1LG1LC_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RF_1LA1RA_0LD1LG_1RC0LB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1RD_1LD0LE_1RA0LA_0LA---_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB---_1RF1RE_1RD0RD_0RB0LG_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_04 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0LA_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_05 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RD1LB_1RF1LE_1RG0LD_0RA0RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LB0LE_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE1RG_1LA1RA_0RD1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD---_1LA1LE_0LF1LC_0RF0RG_1RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_10 : ~halts (TM_from_str "1RB1LD_0RC0RC_1RD1RC_1LA1LE_1RB0LF_0LG0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_11 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_0LE1RF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_12 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE1LG_1LF0RA_1RE0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_13 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LF_1LA1LE_1LF0RG_1LD1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_14 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RG0RF_---0LD_0RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_15 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1RG_1LE1RF_1RD0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE0RB_1LF1RG_0RC1LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_17 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA1LF_1RC0LC_1LD1LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_18 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_1LA1LE_1LF0RG_1LD1RD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1888_19 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1LF_1LC1RE_1LC0RA_1RG0LC_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
