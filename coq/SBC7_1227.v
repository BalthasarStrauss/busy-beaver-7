(* SBC7_1227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1227_00 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0LF_0RD0LF_0RC0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0RF_0LD0RF_0LC0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_01 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0LD0RD_1LC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0RD0LD_1RC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_02 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0LD0RD_1LC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0RD0LD_1RC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_03 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0LD0RD_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0RD0LD_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_04 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0LF0RD_1LC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0RF0LD_1RC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_05 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC0LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC0RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_06 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD---_0LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD---_0RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_10 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0LF_1LC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0RF_1RC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0LF_1LC1RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0RF_1RC1LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_12 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0RD_1LC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0LD_1RC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_13 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0RD_1LC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0LD_1RC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1227_14 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB0RF_0RD0RD_1LC1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB0LF_0LD0LD_1RC1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
