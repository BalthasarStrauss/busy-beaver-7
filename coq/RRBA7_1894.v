(* RRBA7_1894.v — 5 machine-checked BB(7) RRBA proofs (shard 1894) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1894_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LE---_1LA0LG_1RB0RF_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1894_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RG_1LF0LE_1LA1LC_0RG---_0RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1894_02 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1LG_1LF1LE_1RA0LF_0LG1LC_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1894_03 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RE0RD_1RE---_1LA0RG_1LB0RC_0LA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1894_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD---_1RE1RD_1LF1LG_0LB0LF_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
