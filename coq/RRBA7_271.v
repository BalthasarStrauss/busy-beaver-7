(* RRBA7_271.v — 13 machine-checked BB(7) RRBA proofs (shard 271) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_271_00 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LG0LD_1RA0RE_1LF0RD_1LB---_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_01 : ~halts (TM_from_str "1RB0RB_0LC0RC_1LD1RC_---1LE_1LA0LF_1LE1LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD0RB_0LA1LF_0LF---_1LG1RC_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_03 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_0RF1RB_1RE0RE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LA1LE_0RG0RF_0LB1LF_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_05 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RE_1LF1LE_1LD0RG_0RC1LB_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LA_0LD1RE_0RF---_1LA1RA_0LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_1LE0LE_0LF0LE_1LB1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_08 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0LF1LE_---0LF_1LC1LG_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_09 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RA_1LE0LG_---0LF_1LA1LD_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_1RF1RE_0RD0LF_0LA0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_11 : ~halts (TM_from_str "1RB1LE_0LC1LA_0LD1LC_1LE---_0RF1LB_1RG0RE_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_271_12 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RG_1LE1RF_0LF0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
