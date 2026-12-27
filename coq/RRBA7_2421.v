(* RRBA7_2421.v — 5 machine-checked BB(7) RRBA proofs (shard 2421) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2421_00 : ~halts (TM_from_str "1RB0RD_0LC1LG_0LE1LD_1RA0LC_1LF1LB_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2421_01 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD---_0RE0LF_1LF0RG_1LG0RB_0RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2421_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RA_1LF0LE_1LG0LD_1LA1LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2421_03 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RG_0RA1LE_0LF0LE_0RC0RD_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2421_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD1RA_0LE1LE_0LA0LD_1LE---_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
