(* RRBA7_3439.v — 5 machine-checked BB(7) RRBA proofs (shard 3439) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3439_00 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD0RE_1RE0LD_1LF0RG_1LD1LD_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3439_01 : ~halts (TM_from_str "1RB0RC_1LB1RC_1LE0RD_1RE1RF_0LF0RA_0LA1LG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3439_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LG1LC_1RG1LD_0RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3439_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LD_1LA0LD_1RF---_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3439_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RE_1LE---_1LA0LF_1LF1LA_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
