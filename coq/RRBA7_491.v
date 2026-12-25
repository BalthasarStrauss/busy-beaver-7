(* RRBA7_491.v — 17 machine-checked BB(7) RRBA proofs (shard 491) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_491_00 : ~halts (TM_from_str "1RB0RB_0RC1RB_0RD0RC_0RE1RA_1LF0LG_1LE---_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_01 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RB_0LG1LE_1LA0LF_1LA---_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RB0LA_0LC0LF_1RG0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB---_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_04 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD0LG_1LE0RF_1LA0LB_0RD1RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_05 : ~halts (TM_from_str "1RB0LC_0LC0LG_1RF1LD_1RD0LE_1LG1LB_0RG---_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_06 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0LB_1LE0RG_1LA1LD_0RD1LC_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_07 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_1RD0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_08 : ~halts (TM_from_str "1RB0RC_0LC0RE_---0RD_1LE0LG_0RF1LC_1LG1RF_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1RD0LF_1RE1RC_1RA1RG_0RA1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_10 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LE1RD_1LA0RC_0RB1LD_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_11 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_1RC---_1RG0RG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_12 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RG1LD_1LE0LF_1RB0LB_1LE---_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0RA_1RE---_1LA1LE_0LG0LE_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1LF_1LE0RA_1RA1LC_---1LE_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF0RE_0LD0LG_0LB0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_491_16 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LB0RD_1RE1LA_1LE1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
