(* RRBA7_3516.v — 5 machine-checked BB(7) RRBA proofs (shard 3516) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3516_00 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD0RG_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3516_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LD0LC_1RF---_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3516_02 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RF0LD_1LE0LD_0LB0LA_0LG0RA_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3516_03 : ~halts (TM_from_str "1RB0RC_0LC0LF_0RD0LC_1RE0RA_1LB1LG_1LE1RA_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_3516_04 : ~halts (TM_from_str "1RB1LC_0LA0LA_1RD1LA_1RB0RE_1RC1RF_0RG1LB_---0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
