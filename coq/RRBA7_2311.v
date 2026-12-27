(* RRBA7_2311.v — 5 machine-checked BB(7) RRBA proofs (shard 2311) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2311_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RD_1LE0RB_0LF1LC_0RA0LE_0RF0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2311_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RA0RE_1RC1RE_1RG0RE_1LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2311_02 : ~halts (TM_from_str "1RB0RB_1LA1LC_1RD0LF_---0RE_0RB1RG_1LG0LA_1RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2311_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_0LD0RG_1LE---_0LA0RB_0RB0RD_1LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2311_04 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD0LC_0LE0RF_1RA1LC_0RD---_1RD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
