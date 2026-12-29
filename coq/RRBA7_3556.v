(* RRBA7_3556.v — 5 machine-checked BB(7) RRBA proofs (shard 3556) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3556_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LD0LB_0RE0LF_1RF0RA_0RG0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3556_01 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0RA_1LF1LE_---0LC_1RG1LA_0RG0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3556_02 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LF1LD_1RE---_1LA1LE_1RA1LG_1RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3556_03 : ~halts (TM_from_str "1RB0RC_0LA1LD_0RD1RE_1LE1RA_0LF0LG_1LB0LE_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3556_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RE0RC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
