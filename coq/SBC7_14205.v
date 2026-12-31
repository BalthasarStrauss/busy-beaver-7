(* SBC7_14205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14205_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1LE_---0LA_1LA1LG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1RE_---0RA_1RA1RG_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14205_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14205_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1LE_---1RF_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1RE_---1LF_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14205_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RD1RC_1LD1LE_---1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LD1LC_1RD1RE_---1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14205_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1LE0LF_1LA0LG_0RF1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1RE0RF_1RA0RG_0LF1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14205_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RF0LD_1LE0LF_0RA0LG_1RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LF0RD_1RE0RF_0LA0RG_1LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA0LD_1RE---_1LF0LF_0RC1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA0RD_1LE---_1RF0RF_0LC1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE---_0LB0LG_0RC1LE_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE---_0RB0RG_0LC1RE_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE0LG_0LB0LD_0RC---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE0RG_0RB0RD_0LC---_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE0LG_0LB0LD_0RC---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE0RG_0RB0RD_0LC---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE0LG_0LB0LD_0RC---_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE0RG_0RB0RD_0LC---_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LE_0LB0LG_0RC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RE_0RB0RG_0LC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_0RC---_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_0LC---_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_0RC---_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_0LC---_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14205_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1LD_1LE1LG_0LB0LD_0RC---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1RD_1RE1RG_0RB0RD_0LC---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
