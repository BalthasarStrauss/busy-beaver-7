(* SBC7_19332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19332_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_0LC1RG_0RA1LF_0LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_0RC1LG_0LA1RF_0RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19332_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_1RE1LB_1RA0RG_---1LD_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RC_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LC_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19332_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19332_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19332_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RD_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LD_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RF_0RA0LB_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LF_0LA0RB_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_19332_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF0RG_0RA0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF0LG_0LA0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19332_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19332_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_19332_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19332_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LG0LD_0LE---_1LF1LA_0RA0LB_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RG0RD_0RE---_1RF1RA_0LA0RB_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
