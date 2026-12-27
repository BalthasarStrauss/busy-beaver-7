(* RRBA7_3350.v — 5 machine-checked BB(7) RRBA proofs (shard 3350) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3350_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE0LE_0RA1RG_0RC1RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3350_01 : ~halts (TM_from_str "1RB0RC_0LA1RC_1LD1RA_1LE0LA_1RB1LF_1LG1LD_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3350_02 : ~halts (TM_from_str "1RB0RC_0LC---_0LF1RD_1LE0RG_1LF1LD_1RA0LD_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3350_03 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RE0RD_1LE---_0LF0LE_0RG0LC_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3350_04 : ~halts (TM_from_str "1RB0RE_0RC1RF_1RD0RB_0LE0RG_1LA1LD_1LE0RB_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
