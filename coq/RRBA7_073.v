(* RRBA7_073.v — 5 machine-checked BB(7) RRBA proofs (shard 73) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_073_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RD1LB_1RE0RA_1LA1RF_1RG---_0RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_073_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LA0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_073_02 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LG1RD_1LA0RC_0LF---_0RF1RC_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_073_03 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LB_1RE1RD_1LF1LG_0RD1LE_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_073_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_1LA0RG_0RB1LF_1LG1LD_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
