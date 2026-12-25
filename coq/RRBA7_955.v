(* RRBA7_955.v — 5 machine-checked BB(7) RRBA proofs (shard 955) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_955_00 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LD0RA_1LF1RE_0RG0RD_0LB0RC_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_955_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RA_0LE0RE_1RF1LC_0RB0RF_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_955_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RF_1LA0LD_1RC1RE_1LD0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_955_03 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LG1LD_1LE0LD_0RA0LC_0LE0RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_955_04 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD1RD_0LG0RE_---1LF_1LG0LC_1RA0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
