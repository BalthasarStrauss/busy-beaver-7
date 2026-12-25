(* RRBA7_684.v — 5 machine-checked BB(7) RRBA proofs (shard 684) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_684_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0RE0RG_1LA1RD_0LC0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_684_01 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1LE0LC_1LC0LG_1RG1LF_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_684_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0RB_1LF0LE_1LC0LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_684_03 : ~halts (TM_from_str "1RB0RD_0LC1RC_---1RD_1LE1RE_1LF1RA_0RD0LG_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_684_04 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0LE_1LG0LA_1RG1RF_1RC0RF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
