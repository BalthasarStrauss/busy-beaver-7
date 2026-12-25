(* RRBA7_899.v — 5 machine-checked BB(7) RRBA proofs (shard 899) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_899_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_0LA1LD_1RG0LB_0RE---_0RD1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_899_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LE_1LB---_1LA1RF_1RG0LA_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_899_02 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA1RD_1RG0RC_1RA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_899_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RD1LC_1RF1RE_1RF0RD_1LA0RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_899_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RA_0LE0LA_0RF1LD_0RA1LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
