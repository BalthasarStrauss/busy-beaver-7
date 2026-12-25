(* RRBA7_1976.v — 5 machine-checked BB(7) RRBA proofs (shard 1976) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1976_00 : ~halts (TM_from_str "1RB0RF_0LC0LD_0RA1RD_1LB1RE_0RF---_1RG1LF_1LF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1976_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0RC_1RE0RA_1LA---_1LB1LA_1RG1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1976_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LA0RF_0LA1RC_1LB1LF_1RC1RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1976_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RC_1LA1RF_1LD0LE_0RG0LF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1976_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RF_1LE1RB_1LG0LF_0LB0LA_0RF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
