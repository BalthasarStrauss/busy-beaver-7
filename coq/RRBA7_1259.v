(* RRBA7_1259.v — 5 machine-checked BB(7) RRBA proofs (shard 1259) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1259_00 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LE_1RE0RA_1LC0LE_0LG---_0RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1259_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0LF_1LF0RA_1RB1LA_1RB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1259_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RF1LE_1LB0LD_1LC1RB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_1259_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1LB1RE_1RB0RF_0RD1RG_1LF1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1259_04 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LG1LD_1RE0RD_1LB0RD_0RC---_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
