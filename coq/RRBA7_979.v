(* RRBA7_979.v — 5 machine-checked BB(7) RRBA proofs (shard 979) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_979_00 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RF_0LB0LC_0RD1RF_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_979_01 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LB1RB_1LE1LC_1RA1LF_1LG0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_979_02 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD1LG_1LA0LB_1LB---_0LD0RG_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_979_03 : ~halts (TM_from_str "1RB1LA_0LC0RD_0LD1RD_1RE0LA_1RF0RB_1LD0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_979_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_1RG1RB_0RF1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
