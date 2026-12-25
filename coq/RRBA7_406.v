(* RRBA7_406.v — 5 machine-checked BB(7) RRBA proofs (shard 406) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_406_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_0RE0LD_1LA0RG_1RA0RC_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_406_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_0LE---_1LF1LE_1RA1LF_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_406_02 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LE1LB_0RB0LF_0LG1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_406_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0RG0LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_406_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0RD_1RE1LB_0RA0RE_---1RD_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
