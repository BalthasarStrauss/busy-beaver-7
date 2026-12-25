(* RRBA7_371.v — 5 machine-checked BB(7) RRBA proofs (shard 371) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_371_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LA1LD_1LE1LF_1LA---_1RG0LC_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_371_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RE1RF_1LB1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_371_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0LF1LA_0RF1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_371_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LD0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_371_04 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_0RE1LF_0RB1RB_1LB0LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
