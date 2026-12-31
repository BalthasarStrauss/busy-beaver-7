(* SBC7_15677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15677_00 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE---_1LG0RF_0RG0RB_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE---_1RG0LF_0LG0LB_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15677_01 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE0LG_1LF0RF_1LC0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE0RG_1RF0LF_1RC0LB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15677_02 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE0RG_1LF1RF_1LC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE0LG_1RF1LF_1RC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15677_03 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RD1LA_0RE1LG_1LF0RF_1LC0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RB_1LD1RA_0LE1RG_1RF0LF_1RC0LB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15677_04 : ~halts (TM_from_str "1RB1LD_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15677_05 : ~halts (TM_from_str "1RB1LD_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15677_06 : ~halts (TM_from_str "1RB1LD_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15677_07 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RE1LD_1RA0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RE_1LE1RD_1LA0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15677_08 : ~halts (TM_from_str "1RB1LD_0LC1LE_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RE_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15677_09 : ~halts (TM_from_str "1RB1LD_0LC1LF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15677_10 : ~halts (TM_from_str "1RB1LD_0LC1LF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15677_11 : ~halts (TM_from_str "1RB1LD_0LC1LG_0LF0RD_0RE---_1LC1RG_1RD1LA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15677_12 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RD1RC_1LE0RF_0RE1LF_0LA1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LD1LC_1RE0LF_0LE1RF_0RA1LB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15677_13 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15677_14 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
