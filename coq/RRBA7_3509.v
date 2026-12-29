(* RRBA7_3509.v — 5 machine-checked BB(7) RRBA proofs (shard 3509) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3509_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LB_1RE0LF_1LF0RE_1LB---_0LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3509_01 : ~halts (TM_from_str "1RB1LC_0LA1RA_0LD0RF_1LE---_0LF0LG_1LG0RA_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_3509_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_0LE0RF_0RF0LC_0RA1RD_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3509_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LF1LA_1RE---_0RB0RE_1RG1RC_1LA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3509_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA1LF_0LC1LA_1RC0LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
