(* SBC7_19878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE---_0LB0LG_0RG1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE---_0RB0RG_0LG1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE---_0LC0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE---_0RC0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_02 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE---_0RB1RE_0LB0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE---_0LB1LE_0RB0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_03 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE0LG_0LB0LD_1RB---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE0RG_0RB0RD_1LB---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_04 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE0LG_0LB0LD_1RB---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE0RG_0RB0RD_1LB---_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19878_05 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE0LG_0LC0LD_1RB---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE0RG_0RC0RD_1LB---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_1RB---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_1LB---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_1RB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_1LB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_1RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_1LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19878_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF0LD_1LE1RB_0LB0LG_0RB1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF0RD_1RE1LB_0RB0RG_0LB1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE---_0LB0LG_0RG1LE_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE---_0RB0RG_0LG1RE_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE---_0LC0LG_1RB0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE---_0RC0RG_1LB0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE0LG_0LB0LD_1RB---_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE0RG_0RB0RD_1LB---_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19878_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE0LG_0LC0LD_1RB---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE0RG_0RC0RD_1LB---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19878_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LF1LD_1LE1LG_0LB0LD_1RB---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LA_1RF1RD_1RE1RG_0RB0RD_1LB---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
