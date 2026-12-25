(* RRBA7_358.v — 5 machine-checked BB(7) RRBA proofs (shard 358) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_358_00 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RB_0LD1RE_0LA0RG_1RE0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_358_01 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RE_1RF0LE_0LD1LE_0RA0RE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_358_02 : ~halts (TM_from_str "1RB1RD_1LC0RD_---0LD_1LE0LE_0RF0LB_0RA1RG_1RF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_358_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_1LE1RF_1LC0LE_1RC0RD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_358_04 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LA_1RG1LB_1RF0RE_0RD1RB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
