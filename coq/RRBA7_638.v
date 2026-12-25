(* RRBA7_638.v — 11 machine-checked BB(7) RRBA proofs (shard 638) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_638_00 : ~halts (TM_from_str "1RB1LC_0LA1LE_1RD0LG_0RE0RD_1LF0LC_1LB---_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1LF_1LC1RD_0LG0RB_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_02 : ~halts (TM_from_str "1RB0RD_0RC0LE_0LD0RA_1LA1LC_1LG1LF_1RC1LE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_03 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB0LE_1LE1RD_0LG1LF_1RA1LC_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0RB_1LE1RC_1LC0LA_1LG0LE_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LC1RA_---1LE_0LF1LG_1RB0RF_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_06 : ~halts (TM_from_str "1RB---_0LC1RD_0RC1LD_0LE0RG_1LF0LB_1LA0RG_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB0LD_0LE1RF_1RA1LD_0RC0RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF1RE_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_1RE0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_638_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF---_---0RA_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
