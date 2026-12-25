(* RRBA7_384.v — 10 machine-checked BB(7) RRBA proofs (shard 384) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_384_00 : ~halts (TM_from_str "1RB0LD_0LC---_1LF0RD_0RE1RD_1LB1RG_0LA0LB_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RB_1LB0LD_1LG1RF_1RC1RE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_02 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RF_0RB1LE_1LG1LF_0LD0LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_03 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RG1RA_0RA0LE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_04 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0RE_1LE0RB_1LA0LC_1LG1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1RD_---0RC_1LA1RA_1LC0LG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_0LG1LE_0RA1LB_1LB---_0RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_07 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD1RA_0LG1RE_0RB0LA_1LB0RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA0LD_0RE1LA_1RF---_0RC0LF_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_384_09 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LC0LD_1LA1RE_1RF---_1RC1RD_0LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
