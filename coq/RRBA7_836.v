(* RRBA7_836.v — 5 machine-checked BB(7) RRBA proofs (shard 836) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_836_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD1RA_0LE0LD_1RE0RC_1RG0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_836_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LC0LG_1LF0LA_1LA0LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_836_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RD1LC_1RB1RE_1RA1RF_1LG0RD_1RC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_836_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LF_0RD0RB_0LG---_0LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_836_04 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RG_1LE---_1RA1LC_0RB0LE_1LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
