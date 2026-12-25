(* RRBA7_020.v — 5 machine-checked BB(7) RRBA proofs (shard 20) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_020_00 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LD_1RE0RG_1LC0LF_0RA0LB_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_020_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_0RB0LE_1LF0RE_0LA0LG_0LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_020_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RD_1RE1LA_1RF0RD_1LG1RC_1LB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_020_03 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RE_1LE1RB_1RG0LF_0RA1LD_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_020_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LE1RG_1RF0RC_1LB1LF_1LA1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
