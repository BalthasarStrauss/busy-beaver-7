(* RRBA7_292.v — 5 machine-checked BB(7) RRBA proofs (shard 292) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_292_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RE0RB_0LA0LF_0RB1LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_292_01 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RD_0LF0LE_0RG1LA_0RB1LE_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_292_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RD_1LE1RG_1LF0LE_1RA0RC_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_292_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_1RG---_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_292_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_0LD1RE_1LA0LA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
