(* RRBA7_1261.v — 5 machine-checked BB(7) RRBA proofs (shard 1261) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1261_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RG_1LE0LD_1RE1LB_1RF1LE_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1261_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LA_1LE1LG_1RB1LF_0RD---_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1261_02 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_1LB0LE_1RG0LF_0RC0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1261_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RA1RD_1LA0LE_0RC1LA_0RE---_0LB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1261_04 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RF1LD_0LE1LG_0LC1LA_0LA0RF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
