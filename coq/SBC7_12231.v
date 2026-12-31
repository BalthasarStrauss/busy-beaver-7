(* SBC7_12231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RE_0RB0LB_0RA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LE_0LB0RB_0LA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_01 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RE_0RB0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LE_0LB0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_02 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE0RE_0RB0LB_0RA---_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE0LE_0LB0RB_0LA---_1LB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_03 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LB_0LC0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RB_0RC0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_04 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LB_0RB0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RB_0LB0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_05 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LB_0RD0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RB_0LD0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_06 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LF_0LC0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RF_0RC0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_07 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LF_0RB0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RF_0LB0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_08 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LF_0RB0LB_0RA---_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RF_0LB0RB_0LA---_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_09 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1RG_0LC0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1LG_0RC0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12231_10 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1RG_0RB0LB_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1LG_0LB0RB_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12231_11 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0RD_0LE0RF_1LB---_0RA0RE_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12231_12 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF1RD_1LE---_0LC0RF_0RA0LD_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12231_13 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF1RD_1LE---_0LC0RF_0RA0LD_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12231_14 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF1RD_1LE0RA_1RC0LB_1RA---_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
