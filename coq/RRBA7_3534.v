(* RRBA7_3534.v — 5 machine-checked BB(7) RRBA proofs (shard 3534) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3534_00 : ~halts (TM_from_str "1RB---_1LC1RA_1LA1RD_0RE0RE_1LF0RG_0LF0LC_0RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3534_01 : ~halts (TM_from_str "1RB0RG_0LC1LG_1LF1LD_0RE0LE_1LB1RA_0RC---_1LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3534_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0RE0LG_1RB1RA_1LD---_1LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3534_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_0LD1LF_1LA1LG_1RF---_1RB0LC_1RF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3534_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RD1LD_1RA0LC_0RB1RA_0LG0LF_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
