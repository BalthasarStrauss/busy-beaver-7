(* RRBA7_576.v — 5 machine-checked BB(7) RRBA proofs (shard 576) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_576_00 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RA_0LE0LD_1RF0RC_1RE1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_576_01 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RG_1LE0RC_1LF1LA_0LB1LD_1LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_576_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD1RF_0RC0LE_1RF0LB_1LG0LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_576_03 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1RB_0LA0RE_1RF1RE_1LA0RF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_576_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_0LE0LF_1LF1LA_1RG1LD_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
