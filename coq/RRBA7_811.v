(* RRBA7_811.v — 5 machine-checked BB(7) RRBA proofs (shard 811) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_811_00 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RF_1RE1LD_1RA0LE_1RD1RG_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_811_01 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RD1LC_0RE1RA_1RF0RG_1LB1RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_811_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LE1LA_0RA1RE_1RB0LG_0LE---_0LC1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_811_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE---_0RA1LF_0LG1RF_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_811_04 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LA1RD_0RE0LC_1RB1RE_0LD0LG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
