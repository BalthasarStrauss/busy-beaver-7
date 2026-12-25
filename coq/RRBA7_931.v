(* RRBA7_931.v — 5 machine-checked BB(7) RRBA proofs (shard 931) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_931_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_0LD0LA_1RE---_1LA0LC_1LG0LA_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_931_01 : ~halts (TM_from_str "1RB---_0RC0RD_0RD0LA_1LD0LE_1RA0LF_0RA1LG_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_931_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0LC0LA_0RF1RF_0RG0RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_931_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RA1LD_0LE1LG_0LB---_1RC1RF_0LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_931_04 : ~halts (TM_from_str "1RB0RF_0LC0LF_1LE1LD_1LB1RB_1RF1RA_0LD0RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
