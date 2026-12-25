(* RRBA7_097.v — 5 machine-checked BB(7) RRBA proofs (shard 97) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_097_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_0LE1LD_1RF0LG_0RA0RF_1RB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_097_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1LE1RG_1LA1RA_---1LC_1LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_097_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RA_0LE0LD_1RE0RC_1RE0RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_097_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1RA_0LE0LD_1RE0RC_1RE0RG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_097_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RB_1LE0LC_---0LA_1LD1RG_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
