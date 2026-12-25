(* RRBA7_065.v — 5 machine-checked BB(7) RRBA proofs (shard 65) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_065_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE1LD_0LB1LF_---1RF_0RE0RA_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_065_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RF_1LG0RE_1LC1LE_0LD1RC_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_065_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_0RD1RA_0RE1LB_1LD0RF_0RG---_1LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_065_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RF_0RE1LA_0RB---_0RG1RA_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_065_04 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB0RE_1LF1LB_1RA1RG_0LA0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
