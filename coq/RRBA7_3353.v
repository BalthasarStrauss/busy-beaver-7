(* RRBA7_3353.v — 5 machine-checked BB(7) RRBA proofs (shard 3353) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3353_00 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD1RE_0RE0LA_1RC0RF_1RG0LE_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3353_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA1LG_0RF1RE_1RA0RB_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3353_02 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RE_0LA1LD_0RF0RG_1RC0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3353_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_0LA1LE_0RF0RF_---0LC_0RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3353_04 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RG1RD_1LF1RE_0LC---_1RG0LC_0LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
