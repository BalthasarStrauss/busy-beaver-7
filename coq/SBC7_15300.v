(* SBC7_15300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_0RG0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_0LG0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_0RG1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_0LG1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1LG0LG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1RG0RG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1RG0LG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1LG0RG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0LF_1RG0RG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0RF_1LG0LG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0LB0RF_0LG1LF_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0RB0LF_0RG1RF_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15300_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE---_0RA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE---_0LA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
