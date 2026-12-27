(* RRBA7_2966.v — 5 machine-checked BB(7) RRBA proofs (shard 2966) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2966_00 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE1LD_0RE---_1LA0RC_1LG0LG_1LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2966_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0RD_1RE0LD_0RB0LC_1RG0LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2966_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LF_0RC0RG_1LC1LC_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2966_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE0LG_0LB1LF_1RG---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2966_04 : ~halts (TM_from_str "1RB0RC_1RC1LF_1LD---_0RG0LE_1LF0LB_1RA1RD_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
