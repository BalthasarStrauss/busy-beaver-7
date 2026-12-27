(* RRBA7_2990.v — 5 machine-checked BB(7) RRBA proofs (shard 2990) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2990_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD1RC_0LE1RG_1LA---_0LG0LD_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2990_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RG_1LE---_1LA1LF_1RA0LD_0LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2990_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA1LF_0RC1RG_0RC0RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2990_03 : ~halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_0RF0LE_---0LF_1RA1LG_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2990_04 : ~halts (TM_from_str "1RB0RB_1RC0LB_1LD0RG_1RA1LE_0RE0LF_1LD---_0RA1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
