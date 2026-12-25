(* RRBA7_810.v — 5 machine-checked BB(7) RRBA proofs (shard 810) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_810_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD1RC_1RG---_1RD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_810_01 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RF0LD_1LE---_0RA1LG_1RG0RE_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_810_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_1RF1LC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_810_03 : ~halts (TM_from_str "1RB0LD_0LC1RA_0LE0RD_1LC1RE_0RA0LF_1LG1LD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_810_04 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RG1LD_1RD0LE_---1LA_1RG0LD_1LD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
