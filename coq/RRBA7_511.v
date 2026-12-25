(* RRBA7_511.v — 5 machine-checked BB(7) RRBA proofs (shard 511) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_511_00 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA1LE_0RE0LD_0LF0RA_1LG---_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_511_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LC_1RE---_1LF0LC_1RG1LF_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_511_02 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_511_03 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0RG_0LE0LD_1LB1LF_0LD1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_511_04 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1RF_1LE1RB_0LF0LE_0RG0RD_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
