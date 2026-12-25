(* RRBA7_1387.v — 5 machine-checked BB(7) RRBA proofs (shard 1387) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1387_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF0LD_1LE0LC_1LC1LE_1RA1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1387_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_1RF0LD_1RE---_1LF0LG_1LA1RF_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1387_02 : ~halts (TM_from_str "1RB---_0LC0LB_0RA1RD_1RE1RF_0RF1LB_1LG0RC_1LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1387_03 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RA_1RC0LE_0RF0LF_0RC0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1387_04 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
