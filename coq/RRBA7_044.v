(* RRBA7_044.v — 5 machine-checked BB(7) RRBA proofs (shard 44) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_044_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RD1LC_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_044_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_0RE1LB_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_044_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD---_1LC0LE_0LF1LB_0RF1RG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_044_03 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LA0LD_1RE0LC_0RF---_1RG1RF_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_044_04 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RB0RE_---1LE_0RF0LB_1RG1RF_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
