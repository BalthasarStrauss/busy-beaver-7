(* RRBA7_493.v — 18 machine-checked BB(7) RRBA proofs (shard 493) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_493_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LC0LD_1RC1LE_1LF1LA_0RE---_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_01 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LF_1LE1LD_0LF0LC_0RB1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_03 : ~halts (TM_from_str "1RB---_1LC0RB_1LG1LD_1RE0LD_0LC0LF_1RD0RA_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LF1LD_1RB0RB_1LC0RF_1LG0RE_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_05 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RE1LE_1LG0LF_0RE0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_06 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1RB_1LF1RA_---0LA_0LC1LG_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0LG_1LC1LA_1RB0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RD1LD_1LC1LA_1RB1RE_0LG0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RG0LD_1LA1LE_1LG0LF_1RA0LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF1RF_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_11 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0LG_1LE0RC_0RD1LF_1LC0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LE_1LF0LC_1LC---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_13 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LD_1RE1LA_1RC1RB_1RD0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_14 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LD1LB_1LE1RG_1LF1LF_1LA0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_15 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_1LG---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_16 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF---_1LD0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_493_17 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1RB0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
