(* RRBA7_392.v — 5 machine-checked BB(7) RRBA proofs (shard 392) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_392_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_1LE1RG_1RA0RF_0RD1RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_392_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_1RA0RB_1RF0LD_0RG---_1RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_392_02 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RE1LD_1LB0LC_1LA0RE_0LG1RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_392_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_392_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RA_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
