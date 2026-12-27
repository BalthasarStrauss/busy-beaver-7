(* RRBA7_2936.v — 5 machine-checked BB(7) RRBA proofs (shard 2936) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2936_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RC_1LF0RE_1RC1LD_1LE0LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2936_01 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD0LE_1LD0RE_0LA1LF_0LG---_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2936_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RE0LD_0LC---_1LF1RG_1RA1LG_1LE0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2936_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RA_1LE0LC_1RB0LE_1LA0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2936_04 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LG1LD_1LE---_1LF0RA_0RE1RC_1RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
