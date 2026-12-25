(* RRBA7_640.v — 11 machine-checked BB(7) RRBA proofs (shard 640) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_640_00 : ~halts (TM_from_str "1RB---_0RC1LG_0LD0LC_0RE0LG_0RF0RA_1LC1RE_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LD_1LA0LE_0RF1LC_1LE0RG_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_02 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LG_0LC0RB_1LB1LD_1LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_1LG0RE_0LB1RD_1LB0RF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_1LE0LD_1LF1LA_1RC0RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_05 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---1RE_1RF1RC_1LG1LG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_06 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LA1LD_0RE0LC_---1RF_0RG0RA_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_07 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF1LF_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE1LD_0LB0LC_1RF1RG_---0RB_0LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RE_1RG1RE_1LE0LF_0RD1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_640_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
