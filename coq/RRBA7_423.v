(* RRBA7_423.v — 10 machine-checked BB(7) RRBA proofs (shard 423) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_423_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1LE1RD_0LA1RC_0RB0LG_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_01 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LA1LC_0LB1RE_0RF0RG_0RC---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD1LE_1LG0RC_1LF0LA_0LD0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RF_---1LE_0LG1LF_1RA0LB_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_0RE1LG_0RF1RE_1LG1RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_05 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_1LE---_1LC0RB_1RG1RB_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_06 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RG_1LB0RB_1LE1RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LC---_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0RD1RE_0LF1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_423_09 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB1RE_1LF1LB_0LF---_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
