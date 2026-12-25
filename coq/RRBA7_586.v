(* RRBA7_586.v — 17 machine-checked BB(7) RRBA proofs (shard 586) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_586_00 : ~halts (TM_from_str "1RB1RA_0LC0LF_0LE1LD_0LB0LD_0RE1LF_1LA0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0LF_1LA1RB_0RF1RB_1LC1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RE_1LE1LB_1RA1RG_0LB---_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF1LD_1LA---_0RB1LF_1RF0LG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_04 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0RB_1LE1RB_0LA0LE_0RG1LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_05 : ~halts (TM_from_str "1RB1LD_0RC0RE_1RD1RG_1LB1RF_0LE0LF_1LG---_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_0RE1LF_1LB0LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_07 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_0RE1LF_1LC0RA_1RB0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0RC1LE_0LD0LF_0LA1LG_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LB0RA_1LF1LC_1RC0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD1LE_1LB---_0RF1LA_0RG1RF_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_1LE---_0RE1LF_1LA0LA_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_12 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_0LG1LE_1RD0LF_0RB1LC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_13 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LC0LD_1LE1LG_0LF1LA_1RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD0LD_0RE0LC_1RA---_1RA0LG_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_15 : ~halts (TM_from_str "1RB0RB_1LB0RC_1RF0LD_0RE0LG_1LC1RA_---1RE_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_586_16 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0LF_1LB0RA_1LC1LG_1RG---_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
