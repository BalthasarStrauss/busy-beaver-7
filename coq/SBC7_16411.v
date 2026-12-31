(* SBC7_16411.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16411) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_0RF0LG_0LB1LA_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_0LF0RG_0RB1RA_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16411_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16411_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_0RF0RA_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_0LF0LA_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16411_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LB_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RB_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LB_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16411_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LB_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RE_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LE_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LB1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RB1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16411_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RA0LD_1LE---_1RA0LG_0LG1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_0LA0RD_1RE---_1LA0RG_0RG1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
