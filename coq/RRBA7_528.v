(* RRBA7_528.v — 5 machine-checked BB(7) RRBA proofs (shard 528) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_528_00 : ~halts (TM_from_str "1RB---_1RC0LB_1LD1RG_1RE1LD_1LB1RF_1RE0RE_0RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_528_01 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LD_0LE---_1LF0LE_1RA1LF_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_528_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RC_1LF1LE_1LB0LD_1LA1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_528_03 : ~halts (TM_from_str "1RB1RF_0LC1LF_1RF1LD_1RC0LE_0LB---_0RG0RD_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_528_04 : ~halts (TM_from_str "1RB1RG_1LC1RG_1LE0RD_---0RB_1RF0LE_0RB1RA_1RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
