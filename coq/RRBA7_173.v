(* RRBA7_173.v — 5 machine-checked BB(7) RRBA proofs (shard 173) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_173_00 : ~halts (TM_from_str "1RB0RE_0LC0RD_---1RD_1RE0LF_1LD1RA_1LG0LF_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_173_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA0LG_1RB0LD_1RA---_0RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_173_02 : ~halts (TM_from_str "1RB1LG_1LC---_1LG0RD_1RC0RE_1LF1RD_0LA1LB_1LF1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_173_03 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1RG_0LE0LD_1RE1RF_0RG---_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_173_04 : ~halts (TM_from_str "1RB1RF_0LC1LF_1LA0LD_1LE1LB_0RA---_1LB0RG_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
