(* RRBA7_388.v — 5 machine-checked BB(7) RRBA proofs (shard 388) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_388_00 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD1RG_1LE0RB_1LA0LF_0RC0LE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_388_01 : ~halts (TM_from_str "1RB1RD_1LC0LA_1RA1LC_0RG1RE_1LF0RA_1RD0LF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_388_02 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA1LD_0LC1LE_0RF0LG_---1LC_0LF0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_388_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RD1LB_1RB0RE_---1RF_1RB1RA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_388_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RB1LE_1LG0LD_1RG1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
