(* RRBA7_3494.v — 5 machine-checked BB(7) RRBA proofs (shard 3494) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3494_00 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LA0LD_1RE1LA_0RB1RG_0RB0RD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3494_01 : ~halts (TM_from_str "1RB1LE_1RC0RD_1RD1RG_0LA0RB_1LF0LE_1LA1RE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3494_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RA1LD_0LE0LC_0RB0LF_0LC1LG_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3494_03 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD1RD_0LA0LE_1LF0LE_0LA0LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3494_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB1RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
