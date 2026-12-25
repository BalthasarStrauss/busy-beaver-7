(* RRBA7_1773.v — 5 machine-checked BB(7) RRBA proofs (shard 1773) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1773_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RA_1LE0LC_1LF0LF_0RA0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1773_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0LD_0LE1LE_1RF1LB_1RC0RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1773_02 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_0LE0LD_1RF0RC_1RE0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1773_03 : ~halts (TM_from_str "1RB1RB_1LC1LG_1LG0LD_1LE---_1RF1LB_1LD1RG_0RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1773_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LC_1LA1RB_0RB1LA_1RG0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
