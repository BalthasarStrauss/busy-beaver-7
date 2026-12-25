(* RRBA7_055.v — 5 machine-checked BB(7) RRBA proofs (shard 55) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_055_00 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RB_---1LE_1LG1LB_1RA1LF_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_055_01 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LF_1LA1LE_1LA0LD_0RF0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_055_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA0RF_0RG---_1RC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_055_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA0RF_0RG0LA_1RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_055_04 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1LF_0RA1LB_1RF0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
