(* RRBA7_514.v — 16 machine-checked BB(7) RRBA proofs (shard 514) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_514_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_01 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RF1LD_0LE1LG_0LC---_0RG1RA_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD0LD_0RE0LC_1RA---_0LB0LG_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_03 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0LG0RB_1LF---_0RA1LD_0LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_04 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LB1LD_0RA1RE_1LB0RE_1RF1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE1RE_1LG1RF_0RE0LF_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_06 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RF1LD_1LE1LF_1RA0LB_0LG0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_07 : ~halts (TM_from_str "1RB1RF_1LC0LF_---0LD_1LE1LG_1RF0LC_0RG0LA_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1LA1LA_1RF---_1LB0RF_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF0LD_0RB0LE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_1RE0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_11 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RG_1LE0LA_1LB1LA_---0RG_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0RD_1LA1RD_0LF1LG_1RG---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RD_0LE---_1RG0LF_0RE1LA_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_14 : ~halts (TM_from_str "1RB---_1RC1RD_1RD1RB_1LE1RA_1RG0LF_0LG1LE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_514_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LC1RB_1LE1RA_1RG0LF_0LG1LE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
