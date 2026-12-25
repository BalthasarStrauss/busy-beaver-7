(* RRBA7_587.v — 5 machine-checked BB(7) RRBA proofs (shard 587) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_587_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA0LF_1RA1RG_1RB0RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_587_01 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1RE_0RE1RB_1LF0LG_0LB0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_587_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LB1RE_---1LC_1LF0RC_1RG0LF_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_587_03 : ~halts (TM_from_str "1RB0RA_0LB0LC_0LD1LG_1RE---_0RF1RA_1LD1LG_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_587_04 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LF1LD_1LE0LD_1RA0RC_1RE0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
