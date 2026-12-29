(* RRBA7_3531.v — 5 machine-checked BB(7) RRBA proofs (shard 3531) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3531_00 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1RD_1RE1LB_---0RA_1RG0RA_1RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3531_01 : ~halts (TM_from_str "1RB1LC_0RC---_0LD1RE_0LE1RF_0RG1LF_1LD0LA_0RF0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3531_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LA1LE_1RF0RG_---1LE_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3531_03 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LD0RB_0RE1RF_1LF1RA_1LG---_1RE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3531_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LE_0LC1LA_1RG1RB_0LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
