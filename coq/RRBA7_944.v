(* RRBA7_944.v — 5 machine-checked BB(7) RRBA proofs (shard 944) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_944_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_0RE1LD_0RE1RG_0LF0RF_1LG---_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_944_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RD0RB_1LE1RE_1RG1LF_1RA0LF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_944_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RD0RB_1RA1LF_0LG1RD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_944_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_0LC1RA_1LF0RA_0RD1LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_944_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0RE1LE_1LG1RF_0RC0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
