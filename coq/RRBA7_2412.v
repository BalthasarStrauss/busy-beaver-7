(* RRBA7_2412.v — 5 machine-checked BB(7) RRBA proofs (shard 2412) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2412_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD1RE_1RE1LD_1RC0RA_0RG1LF_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_2412_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_0RB0LE_1LF0RD_0LC0LG_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2412_02 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RE_1LE0LA_1RF1RG_0LD1LA_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2412_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RE_0LB1RE_0RA0RC_0RC0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2412_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RA_1RE---_1LB1RE_1LE1LF_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
