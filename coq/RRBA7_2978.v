(* RRBA7_2978.v — 5 machine-checked BB(7) RRBA proofs (shard 2978) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2978_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE0LA_1LA---_1RA1RG_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2978_01 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LC_0LE0LG_0RF---_1LE1RA_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2978_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0LE1LC_0RF---_1RG1RA_1LE0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2978_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RC0LD_1LA---_1RF0LE_1RB0RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2978_04 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RB0RD_1LE1RC_1LA0LC_1LG1LE_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
