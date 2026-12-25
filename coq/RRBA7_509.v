(* RRBA7_509.v — 5 machine-checked BB(7) RRBA proofs (shard 509) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_509_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB1RC_1RC0LF_1RF0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_509_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RC_1LA0LE_0LA0LF_1RA1LG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_509_02 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_1LE---_1LA1LF_1RE0LD_1LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_509_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RD_0RB1RD_0LG0LF_1LD---_0LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_509_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1LD1RE_1RB0RD_1LB1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
