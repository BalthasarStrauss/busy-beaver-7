(* RRBA7_703.v — 5 machine-checked BB(7) RRBA proofs (shard 703) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_703_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LA_0LG1LC_0LC0RF_0RA---_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_703_01 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_703_02 : ~halts (TM_from_str "1RB0LD_1RC0LB_0LD0RF_1LE0RD_1LB---_0RC1RG_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_703_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LC_0RB0LG_1LF1RA_0RE---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_703_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RC_1LE0LD_1RA1LE_1RG0RA_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
