(* RRBA7_1892.v — 5 machine-checked BB(7) RRBA proofs (shard 1892) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1892_00 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RA_1RG0RE_1LF1RD_1LC0LF_1RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1892_01 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RC_1RF1LA_1LC---_1LB1RF_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1892_02 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD1LF_1RA0LE_---0RC_0RG0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1892_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_0RF0LD_0LE1LA_1RF0LA_0RA0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1892_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RB_1LE0LG_0LA1LC_1LC1LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
