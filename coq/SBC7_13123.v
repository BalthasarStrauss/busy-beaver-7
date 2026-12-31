(* SBC7_13123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13123_00 : ~halts (TM_from_str "1RB---_0LC0LC_1LD0RD_1RE0LG_1RF1RB_1LF1LB_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_1RD0LD_1LE0RG_1LF1LB_1RF1RB_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_01 : ~halts (TM_from_str "1RB---_0LC0LD_0LE1LA_0RB0RE_1RF1LG_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0RE1RA_0LB0LE_1LF1RG_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_13123_02 : ~halts (TM_from_str "1RB---_0LC0LD_1LE0LD_1RA1LC_1RF1RE_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_03 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_0RB0LE_1RC1LB_1LD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_0LB0RE_1LC1RB_1RD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_04 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_0RF0LE_1RC1LB_1LD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_0LF0RE_1LC1RB_1RD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_05 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_1RF0LE_1RD1LB_1LD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_1LF0RE_1LD1RB_1RD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13123_06 : ~halts (TM_from_str "1RB---_0LC0LD_1RG1LA_0RE0LE_1RF1LB_0RB0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LG1RA_0LE0RE_1LF1RB_0LB0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_07 : ~halts (TM_from_str "1RB---_0LC0LD_1RG1LA_1RF0LE_1LF1LB_1LG0RB_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LG1RA_1LF0RE_1RF1RB_1RG0LB_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_08 : ~halts (TM_from_str "1RB---_0LC0LE_1RD0LC_1LB0RF_1RF0RD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13123_09 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG0LE_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG0RE_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13123_10 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1LD_1LE1LA_0LB0RC_0RG1LF_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RE_1LF1RD_1RE1RA_0RB0LC_0LG1RF_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13123_11 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1RC_1LF1RE_0LA0RC_1LE1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RD1LC_1RF1LE_0RA0LC_1RE1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13123_12 : ~halts (TM_from_str "1RB---_0LC0LF_1LE0RD_1RC1LD_1LA1LF_1LB1LG_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1RE0LD_1LC1RD_1RA1RF_1RB1RG_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13123_13 : ~halts (TM_from_str "1RB---_0LC0LF_1RF1LD_1LE1LG_0LC0RG_0RD0LE_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RF_1LF1RD_1RE1RG_0RC0LG_0LD0RE_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13123_14 : ~halts (TM_from_str "1RB---_0LC0LG_0LF0RD_1RE0LC_1LF1RG_0RD1LA_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF0LD_1LE0RC_1RF1LG_0LD1RA_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
