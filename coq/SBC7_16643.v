(* SBC7_16643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_00 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RB0RB_0LG1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LB0LB_0RG1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_01 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RB0RB_0LG1RE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LB0LB_0RG1LE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_02 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RB0RB_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LB0LB_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_03 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_04 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LE_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_05 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_06 : ~halts (TM_from_str "1RB1RB_1LC1LF_0RA0LD_1LE---_1RE0RB_0LG1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RF_0LA0RD_1RE---_1LE0LB_0RG1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16643_07 : ~halts (TM_from_str "1RB1RB_1LC1LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_08 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RB_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LB_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_09 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RB_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LB_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_10 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RA_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LA_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_11 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RB_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LB_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_12 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RB_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LB_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16643_13 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RA0LD_1LE---_1RF0RB_0LC0RF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LA0RD_1RE---_1LF0LB_0RC0LF_0RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16643_14 : ~halts (TM_from_str "1RB1RB_1LC1LG_0RD1LB_0RF0LE_1RC0LA_0LA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1RG_0LD1RB_0LF0RE_1LC0RA_0RA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
