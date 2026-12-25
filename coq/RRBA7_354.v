(* RRBA7_354.v — 5 machine-checked BB(7) RRBA proofs (shard 354) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_354_00 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD1LC_1LB0RA_0LG1LF_0LD0LF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_354_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_1LF1LA_0RA0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_354_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RC_0LA0LF_1LA0RD_---0LG_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_354_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD1LC_1RE1RA_1LF1RC_1LE0LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_354_04 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RA_0LE0LD_1RF0RG_1LC0RC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
