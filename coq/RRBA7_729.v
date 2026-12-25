(* RRBA7_729.v — 5 machine-checked BB(7) RRBA proofs (shard 729) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_729_00 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD1RA_0LE0LD_0RF0RC_1LA0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_729_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_---1LD_0RE0LD_1RA0RF_0LE1RE_0LB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_729_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LC_0RF---_1LE1RG_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_729_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_1RE0LG_1LF0RA_1LD1RF_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_729_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RB_0LE1RA_1LB1LC_1RG0LG_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
