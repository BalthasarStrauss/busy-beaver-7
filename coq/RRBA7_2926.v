(* RRBA7_2926.v — 5 machine-checked BB(7) RRBA proofs (shard 2926) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2926_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_1LC0LG_1LF1RA_1RG0RC_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2926_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1LB_1RE1RF_0LA1LB_0RG---_1RB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2926_02 : ~halts (TM_from_str "1RB1RA_0LC0RA_0LE1LD_1RA0LC_0RE1LF_1RD0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2926_03 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LE0LC_0LA0LF_1LG0RA_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2926_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LB_1LE1RF_1RD0LC_1RG1RE_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
