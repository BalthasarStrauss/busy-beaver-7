(* RRBA7_2947.v — 5 machine-checked BB(7) RRBA proofs (shard 2947) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2947_00 : ~halts (TM_from_str "1RB1RA_0LC0LG_---1LD_1RE1LF_0RA1LE_0RB0RG_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2947_01 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1LC_1LB0RC_1RG1LF_1LE0LF_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2947_02 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_---0RF_1LA0LG_0RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2947_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RD1LB_1LC0RE_0LA1RF_1RA0RD_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2947_04 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RF_0RB1LE_1RB0LA_0LD1LB_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
