(* RRBA7_2322.v — 5 machine-checked BB(7) RRBA proofs (shard 2322) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2322_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA0RF_1RF0LB_0RD---_0LG0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2322_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LG_1LF0RA_1RB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2322_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RG_1RB0RD_1LA0LC_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2322_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_1LE---_0LB0LF_0LG1RG_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2322_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD0LC_1RE1LD_1RG1RF_1LD0RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
