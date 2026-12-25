(* RRBA7_024.v — 5 machine-checked BB(7) RRBA proofs (shard 24) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_024_00 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0LD_0LB1LE_1RF1LA_1LB0RE_0RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_024_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_1LE0RA_1RE0LF_0RF1RA_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_024_02 : ~halts (TM_from_str "1RB---_1LC0RB_1RD0LC_1LE0RD_1RF1LE_1RB1RG_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_024_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0RD_1LE1RD_1LF0LC_1LG0LE_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_024_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0LD_0RE0LB_0RB1LB_1LD1RF_1RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
