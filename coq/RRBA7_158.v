(* RRBA7_158.v — 5 machine-checked BB(7) RRBA proofs (shard 158) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_158_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RF0LD_1LE---_0LB0LF_0LG0RA_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_158_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1LC_1LC1RE_1LF0RD_1RA0LF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_158_02 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1RF_0LE0LD_1LF1LA_1RB0LG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_158_03 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RC0LD_1RE---_1LF0LG_1LA1RF_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_158_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_1RB1LF_1RA---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
