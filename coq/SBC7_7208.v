(* SBC7_7208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_7208_00 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RE_0RC0LE_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LE_0LC0RE_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_01 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RE_0RC0RB_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LE_0LC0LB_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_02 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RE_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LE_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_03 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RG_0RC0LE_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LG_0LC0RE_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_04 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RG_0RC0RB_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LG_0LC0LB_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_05 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE0RG_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE0LG_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_06 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RB_0RC0LE_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LB_0LC0RE_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_07 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RB_0RC0RB_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LB_0LC0LB_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_08 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RB_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LB_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_09 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RD_0RC0LE_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LD_0LC0RE_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_10 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RD_0RC0RB_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LD_0LC0LB_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_11 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RD_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LD_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_12 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RF_0RC0LE_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LF_0LC0RE_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_13 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RF_0RC0RB_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LF_0LC0LB_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7208_14 : ~halts (TM_from_str "1RB1LB_0LC---_1LF1RD_0RE1RF_0RC1LF_0LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RF1LD_0LE1LF_0LC1RF_0RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
