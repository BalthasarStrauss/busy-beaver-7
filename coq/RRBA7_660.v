(* RRBA7_660.v — 5 machine-checked BB(7) RRBA proofs (shard 660) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_660_00 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RF0RC_1RE0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_660_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_0LC1RB_1RA1RG_0RB0RD_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_660_02 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RA_0LE0LD_1RE1RF_1LG---_1RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_660_03 : ~halts (TM_from_str "1RB0LA_1RC1LB_1LB1RD_1RF0RE_1LB1RD_1LA0RG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_660_04 : ~halts (TM_from_str "1RB0RB_0RC0RA_1LD1LG_0LE0LF_0LF0LC_1LA1RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
