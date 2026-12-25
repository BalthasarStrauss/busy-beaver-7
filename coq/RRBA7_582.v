(* RRBA7_582.v — 10 machine-checked BB(7) RRBA proofs (shard 582) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_582_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0RE1LF_0RF1RA_1LC0LG_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_01 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_0RE0LB_1LE1RF_0RC1LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_02 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LC_0RA0LE_1RA0LF_0LC1LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_0RA1LG_1RF1RE_1RB0LC_1RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_1RA0LC_0LA0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_05 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD1RF_1LB0LB_0LA1LF_1LD0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_06 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LA_1RE---_0RB1LE_1RG0LE_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LG1LD_0RE0LB_1RA1RE_0RA0LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_08 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LB0RF_0RF0RE_1LA0LE_1LE1RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_582_09 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD---_0RF1RE_1LB0RD_1LG1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
