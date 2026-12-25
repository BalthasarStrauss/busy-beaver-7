(* RRBA7_751.v — 5 machine-checked BB(7) RRBA proofs (shard 751) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_751_00 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD1LF_1RE1LD_0LC0RA_---1LG_1LE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_751_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RC_0LE0LD_1RF0RC_1RF0RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_751_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LF_1LG1LF_1RA0LB_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_751_03 : ~halts (TM_from_str "1RB1RG_0LB1RC_1LD0RA_1RE1LD_0RF1RF_1LB0RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_751_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1LG_---0RE_1RF1RG_0RC1RE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
