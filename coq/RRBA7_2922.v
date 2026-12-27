(* RRBA7_2922.v — 5 machine-checked BB(7) RRBA proofs (shard 2922) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2922_00 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD---_1LB1RG_0LF1RB_1RB0LB_0RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2922_01 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RF_0LA0LB_1LD---_0RG0LB_1RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2922_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD0RG_1LE---_0LA1RF_0RB0RD_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2922_03 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA1RD_0RF1LE_1LB0LE_---1LC_1LD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2922_04 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LG0LB_0LF---_0RC0LF_1RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
