(* RRBA7_227.v — 19 machine-checked BB(7) RRBA proofs (shard 227) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_227_00 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD1RB_0RE---_1RF0LE_1LG0LF_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LF_1LB0RE_1RC1RB_1LD1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_02 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_0LA0LC_1RF0RF_1LB0RB_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_---0RE_0LF1RG_1LG1RB_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_04 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1LA1RE_0LF1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0LF_---0RD_0LA1LG_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_06 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_---0RG_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_07 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RC_0LA0LE_0RE0LF_0RB---_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_08 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF1LD_1RA0LE_0RC0RF_0LA0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_09 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LC_1RE0LF_0LC0RA_1LE1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF1LA_---0RB_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LG_1RE0LB_1LF---_1RA0LG_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_12 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD---_0RA1LE_1RF0LD_1RG1RE_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_13 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1LG_1LE0RF_0RB0LE_1RA0LG_1RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RG_1RE1LF_0RF0RB_1LG---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RA0RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_16 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RG_1LE---_0RB1LF_1RA0LE_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_17 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1RD1RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_227_18 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF0RD_1LA1LE_1LD0RB_---0LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
