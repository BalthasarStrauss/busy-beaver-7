(* RRBA7_2964.v — 5 machine-checked BB(7) RRBA proofs (shard 2964) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2964_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_0LG1LE_1LC0LF_1RG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2964_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD0LB_0RA1RE_0RF0LC_1LE1RD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2964_02 : ~halts (TM_from_str "1RB---_1LC0LB_1LF0LD_1RE0RG_1LB1RD_1LD1LA_1RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2964_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RG_0RF---_0RD0RB_1RD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2964_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD0RG_1LC---_1LD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
