(* RRBA7_001.v — 5 machine-checked BB(7) RRBA proofs (shard 1) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=True *)
Lemma rrba_001_00 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RA1LD_0LC1LE_0LF0RC_1RG1LG_0RA---") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB0LB_1RC1LB_0LA1RD_0RC1RE_0RF0LC_1LG1RG_0LA---") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=True *)
Lemma rrba_001_01 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1LD_0RE1LF_1LD1RE_1RE0LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_mir _ (TM_from_str "1LB0LD_0LC---_1RB1RD_0LE1RF_1RD1LE_1LE0RG_0RA1RC") (8%nat, 16%nat) 1%nat 0%nat 2000%N). check_mirror_id7_rrba. vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_001_02 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0RA_1RE1LF_0LC---_1LG0LE_1RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_001_03 : ~halts (TM_from_str "1RB0RF_0RC0RF_0LD---_0LE0LB_1LA1LF_0RG1LC_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_001_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_0LB1RG_1LB0LE_---0RD_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
