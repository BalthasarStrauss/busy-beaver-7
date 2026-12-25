(* RRBA7_799.v — 5 machine-checked BB(7) RRBA proofs (shard 799) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_799_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RF_1RE0RA_1LC0LE_1LG1LE_0RD0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_799_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA1LF_0LC1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_799_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LC_1LE---_0RB0RF_---1RG_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_799_03 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RD1LB_1LE1LG_1LA0LD_1LD1RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_799_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RE1LD_1RA1RF_1LE0RE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
