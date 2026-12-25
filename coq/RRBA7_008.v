(* RRBA7_008.v — 5 machine-checked BB(7) RRBA proofs (shard 8) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_008_00 : ~halts (TM_from_str "1RB1LD_0RC0RC_1LC1RA_0LA1RE_---0RF_1LD1RG_1RD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_008_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RB_1LB0LG_0LA1RF_0LB0LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_008_02 : ~halts (TM_from_str "1RB1LF_1LC1RB_0LD1LD_1RE0LC_0RE1LA_1LA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_008_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LD1LC_0RA1LC_0RA1RF_0RG1RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_008_04 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LG_1RE1RB_1LF0RD_0RA0LB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
