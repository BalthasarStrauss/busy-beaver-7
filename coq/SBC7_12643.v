(* SBC7_12643.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12643) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_00 : ~halts (TM_from_str "1RB---_0LC0LD_0LD0RD_1RE1LG_1RF0LC_1LB0LC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RD0LD_1LE1RG_1LF0RC_1RB0RC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_01 : ~halts (TM_from_str "1RB---_0LC0LD_0RD0RC_0LE1RF_1RF1LG_0RG0LB_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LD0LC_0RE1LF_1LF1RG_0LG0RB_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_02 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LD_0LE0RF_1RF0LF_0RG1LA_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_12643_03 : ~halts (TM_from_str "1RB---_0LC0LE_1RE1LD_1LB0RF_0RD1LG_0LC1RE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LE1RD_1RB0LF_0LD1RG_0RC1LE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_04 : ~halts (TM_from_str "1RB---_0LC0LF_1LA0RD_1RE---_1LB0LG_1LE0RA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RA0LD_1LE---_1RB0RG_1RE0LA_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12643_05 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1RD_0RD1LF_1LB1LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1LD_0LD1RF_1RB1RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12643_06 : ~halts (TM_from_str "1RB---_0LC0LF_1RE1LD_1LB1LA_0RD1LG_0LC0RC_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LE1RD_1RB1RA_0LD1RG_0RC0LC_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12643_07 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LB_1RE1RB_1LB1LF_1RD0RF_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RB_1LE1LB_1RB1RF_1LD0LF_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_08 : ~halts (TM_from_str "1RB---_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1LE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1RE_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RF1LD_1LE0RE_0LC1LA_0RD0LB_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1LF1RD_1RE0LE_0RC1RA_0LD0RB_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_10 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE1LG_0RF0LB_1LB0LG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE1RG_0LF0RB_1RB0RG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_11 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LG1LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RG1RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12643_12 : ~halts (TM_from_str "1RB---_0LC0RC_0LE0RD_1LB0RE_1LF1RB_1RF1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12643_13 : ~halts (TM_from_str "1RB---_0LC0RC_1LE0RD_1LA0RG_0LF0LG_1RB1LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1RE0LD_1RA0LG_0RF0RG_1LB1RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12643_14 : ~halts (TM_from_str "1RB---_0LC0RC_1LF1LD_1RE0LE_0LG1RC_0LA0RB_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1RF1RD_1LE0RE_0RG1LC_0RA0LB_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
