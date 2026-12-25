(* RRBA7_293.v — 11 machine-checked BB(7) RRBA proofs (shard 293) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_293_00 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB1RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_01 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RA1LD_1LE---_1LF0RC_1RA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_02 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA0LG_1LB0LC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0LG0LE_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_0LB0RA_---1LC_1LD0RG_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_05 : ~halts (TM_from_str "1RB1LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_0LG---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_07 : ~halts (TM_from_str "1RB---_0RC1RE_1RD1LA_1LC1LE_1LD0RF_0LG1RE_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_08 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1LE1RG_1LA1RA_---1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RE_0LB---_1LF1RA_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_293_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
