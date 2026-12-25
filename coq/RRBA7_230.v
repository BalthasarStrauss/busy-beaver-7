(* RRBA7_230.v — 10 machine-checked BB(7) RRBA proofs (shard 230) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_230_00 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LG_1LE1LD_0LF0LC_0RB1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_01 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD0LD_0RE1LE_1RA0LF_1LG1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_02 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LE0LC_1LF0LB_1RG0RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_03 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD0RB_0LG1LE_1LA0LF_1LA---_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_04 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RG_1LA1RD_1LB1LF_0LE---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_05 : ~halts (TM_from_str "1RB1LF_1LC1RC_0LD0LC_0LE0RG_0RF1LC_1RF1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_06 : ~halts (TM_from_str "1RB---_1LC0RB_1RG0LD_1LE1LD_1RF0LF_0LC0RA_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_07 : ~halts (TM_from_str "1RB1LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC0RA_1LC1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_230_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LB_1LA---_0RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
