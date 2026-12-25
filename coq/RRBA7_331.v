(* RRBA7_331.v — 15 machine-checked BB(7) RRBA proofs (shard 331) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_331_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1LB0RF_0RG---_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_01 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LC0LD_1LE1RF_1LF0LG_0RB1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RF_1RG0LE_0RG1LF_1LG1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_03 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1LD_0RD0RE_0RB0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_04 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RB_1LE1RE_0LB0RE_1LG1LD_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LG_0RF0RA_1RA1LB_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_06 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1LF_1RE0LB_0LC1RF_1LC0RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_07 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RC1LE_0LG0LF_0RE0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_08 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD0RF_1LA1LA_0LG0LA_1LA0RE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_09 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LF0LD_1LE1LG_1RF1RB_0RF0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD1LC_1LE1RA_0RE1LF_0RB0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_11 : ~halts (TM_from_str "1RB1RG_0LC0LB_0LF0RD_1RE1LF_1RF0RA_1LD1LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1RF---_0LA0RA_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RE_0LD1LE_1LG1RF_---0RB_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_331_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RD_1LE---_0RB1LF_1RA0LE_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
