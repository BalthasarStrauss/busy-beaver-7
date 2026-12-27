(* RRBA7_2989.v — 5 machine-checked BB(7) RRBA proofs (shard 2989) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2989_00 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LF1LD_0LE---_1LA1RF_0RG0LE_1RB1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2989_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_1LD1LA_1RE0LF_0RE1LA_0LD0LG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2989_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RE_0LA0RA_1RF0LB_0RD---_0LG0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2989_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD0LB_0RE0LG_1RB1RG_1RG---_0RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2989_04 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD1LF_0RA1LD_0RC1RE_0LG0LF_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
