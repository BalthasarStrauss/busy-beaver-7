(* RRBA7_771.v — 5 machine-checked BB(7) RRBA proofs (shard 771) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_771_00 : ~halts (TM_from_str "1RB1LF_0LC0RB_1LD1LA_1RE0LD_1LA1RG_1LC---_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_771_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD0RE_0LE0LB_0RF1RG_1RG---_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_771_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LA1RD_1RC---_1LG0LA_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_771_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RA_1LE1LD_0LA0LC_0RB0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_771_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RF_0LE0LD_1RB1LE_1RG---_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
