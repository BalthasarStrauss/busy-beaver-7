(* RRBA7_2954.v — 5 machine-checked BB(7) RRBA proofs (shard 2954) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2954_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LD1LC_0LE0LB_1RA0LC_0RA0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2954_01 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_---0RD_1LA1RB_0RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2954_02 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RG_0LE0RD_1RF0LA_0RG0LD_1LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2954_03 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RF_0LA0RB_0LC1LG_0RD1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2954_04 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD0LG_0LE1LD_0RA0RE_1RG1LC_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
