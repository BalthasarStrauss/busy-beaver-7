(* RRBA7_035.v — 5 machine-checked BB(7) RRBA proofs (shard 35) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_035_00 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD1RG_1RE1LD_1LA1RF_1RD0RE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_035_01 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RC1RD_1LE1RF_---1LF_1LA0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_035_02 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1RE1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_035_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RD1LB_1RB0RG_0RD1RF_1LG---_0RD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_035_04 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LC_0RE---_1LF1RE_1LD1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
