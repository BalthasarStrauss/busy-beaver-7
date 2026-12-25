(* RRBA7_2128.v — 5 machine-checked BB(7) RRBA proofs (shard 2128) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2128_00 : ~halts (TM_from_str "1RB1LD_1LC---_1RD1RC_1RE0RF_1LF1RA_0LG0LF_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2128_01 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RC_1LA1LF_---0RD_0RG0LG_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2128_02 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD0LC_1LE0RD_1RA1RF_---0LD_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2128_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_1RG1RB_1LC---_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2128_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0RE0RD_0RF1RA_1RG0LC_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
