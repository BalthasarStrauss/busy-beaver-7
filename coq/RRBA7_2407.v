(* RRBA7_2407.v — 5 machine-checked BB(7) RRBA proofs (shard 2407) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2407_00 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RF1RD_1LB0LE_---1LB_1RA1RF_1LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2407_01 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LE1LD_1LB0LG_1LF---_1RA1RF_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2407_02 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LE1LD_1LB0LF_1RA---_1RE0LD_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2407_03 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LF_1LA1LE_0LG0LD_---1RB_0RG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2407_04 : ~halts (TM_from_str "1RB1LG_1LC0LB_0RE1LD_1RE0RB_1RF1RD_0LA1LF_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
