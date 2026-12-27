(* RRBA7_2342.v — 5 machine-checked BB(7) RRBA proofs (shard 2342) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2342_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RE_1RE0LF_1LD0LC_1RA0LE_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2342_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LE1LA_0RB1LA_0RF1RG_1LC---_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2342_02 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LC0LD_1LE1LD_1LF0RA_1LG---_1RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2342_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RA_1LE---_0LA0LF_0LD0RF_0RC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2342_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1RF---_0RG0RD_1RB0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
