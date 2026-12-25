(* RRBA7_442.v — 5 machine-checked BB(7) RRBA proofs (shard 442) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_442_00 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LG0LD_1RA0LC_1RF0RB_1RA---_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_442_01 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LA1LD_0LE1LF_0RB---_1RG0LC_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_442_02 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RC_0RE0LE_1LA0LG_1LD1RF_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_442_03 : ~halts (TM_from_str "1RB1LF_0LC1LC_1RG1RD_1RE0RD_1LA0LC_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_442_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA1RE_0LE0LA_0RC0LF_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
