(* RRBA7_1148.v — 5 machine-checked BB(7) RRBA proofs (shard 1148) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1148_00 : ~halts (TM_from_str "1RB1RE_0LC---_0RE1LD_0LC1LD_1RF1RG_0LG0RC_0RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1148_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_1LA0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1148_02 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RD1LB_0LE1RD_1LA1RF_0RC0RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1148_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RE_0LE0RA_1LC1LE_0RG0RB_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1148_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LA1LE_1LF0LD_1RE1LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
