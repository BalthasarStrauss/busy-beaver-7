(* RRBA7_484.v — 5 machine-checked BB(7) RRBA proofs (shard 484) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_484_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1LC_0RA1RE_1RG0RF_1LB1RE_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_484_01 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0LF1LA_0LG---_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_484_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RC_0LA0LE_1LF0RB_0LD1LB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_484_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1RC_0LA0RA_0LF0RB_0RA1LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_484_04 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0RC1RC_1LG0LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
