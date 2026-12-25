(* RRBA7_390.v — 5 machine-checked BB(7) RRBA proofs (shard 390) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_390_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_0RG1LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD3 mir=False *)
Lemma rrba_390_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_1RB0LF_1RF1RA_0RC0LD_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_390_02 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE1LD_1LA0LC_1LA---_1RG0LE_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_390_03 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE0LG_1LA1LF_0LG---_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_390_04 : ~halts (TM_from_str "1RB1RD_0RC1RB_0LD1RA_1LE---_1LF0LE_0RG0LG_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
