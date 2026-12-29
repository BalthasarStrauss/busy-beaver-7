(* RRBA7_3483.v — 5 machine-checked BB(7) RRBA proofs (shard 3483) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3483_00 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE1LD_1LE1LG_1RB0LE_0RB0LA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3483_01 : ~halts (TM_from_str "1RB1RC_0RC1LA_1LD0RG_0LA1LE_1LF---_1LC0LC_1LC1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3483_02 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD---_1RG1RE_1LF1LA_0LD0LE_1RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3483_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_0RD---_1RE0LD_1LF0RG_1LD0LF_0RA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3483_04 : ~halts (TM_from_str "1RB1LD_1LB1RC_0RA0RD_1RE0LF_1RF0RA_1LD0RG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
