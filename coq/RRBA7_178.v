(* RRBA7_178.v — 5 machine-checked BB(7) RRBA proofs (shard 178) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_178_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LB1RD_1LA0LF_1LD1LG_0LA0RF_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_178_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RB_1LG0LA_1LF0LD_1LB0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_178_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RC_0LE0RC_0LA1LB_0RG0LG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_178_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LF_1RE0RA_1LC1LA_1LC0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_178_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RE1LD_1RA1RF_0RE0RE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
