(* RRBA7_070.v — 5 machine-checked BB(7) RRBA proofs (shard 70) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_070_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_1RG0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_070_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RE_0RE1LA_1LD1RF_1RG0RB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_070_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RF_0RE1LA_1RE0RB_0RG1LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_070_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF---_1LB0RB_1LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_070_04 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RB_0LG0LE_1RF1LA_1LC---_0RB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
