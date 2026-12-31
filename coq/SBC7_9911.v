(* SBC7_9911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_9911_00 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD1RB_1LE0RC_0LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RD_1LD1LB_1RE0LC_0RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB---_0RA0LA_0LG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB---_0LA0RA_0RG---_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0RF1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0LF1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0RG---_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0LG---_0RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LA_0RG---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RA_0LG---_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA0LG_0LD---_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA0RG_0RD---_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LB_0RA1RF_0LD1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RB_0LA1LF_0RD1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LD_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RD_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LG_0RA0LA_0LD---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RG_0LA0RA_0RD---_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LG_0RA0LA_0LD---_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RG_0LA0RA_0RD---_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0LG_0RA0LA_0LD---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0RG_0LA0RA_0RD---_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9911_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_0LD1RE_1LB0RC_0RA0LA_0LG---_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_0RD1LE_1RB0LC_0LA0RA_0RG---_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
