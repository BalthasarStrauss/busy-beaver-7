(* RRBA7_535.v — 16 machine-checked BB(7) RRBA proofs (shard 535) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_535_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LF1RA_1LG1LA_0RB0RC_---1LD_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_01 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LD0LC_0RB0RE_---1RF_1RB1RG_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_1LF1RE_0RB0RE_0LD0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1LE_1LF0RG_0RA1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_1LA1LF_0RB0LG_0RB0LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_05 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_0RB1RG_0RD0LF_0LA0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_06 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB0LG_0RA0LB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_07 : ~halts (TM_from_str "1RB0LG_0LC1LD_1LA0RD_1LE1RC_0LF1LC_0RF1RD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_08 : ~halts (TM_from_str "1RB1LB_0RC1RD_0LD0RA_1LE---_1LF0LE_0LG0LA_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_09 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LF_---0RB_0LG1LA_1RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_10 : ~halts (TM_from_str "1RB0LG_1RC0RG_0LD1LB_---1LE_0RA0LF_1LA1LC_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_11 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RG1RA_0RA1RF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LE_1LA1RG_0LA0LF_1LA0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_13 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD0RA_1LE0LD_1LA1LF_---0LG_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_14 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RA1RD_1RE0RE_1LC1RA_---0LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_535_15 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LA1RE_1LE1LF_0RF0LD_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
