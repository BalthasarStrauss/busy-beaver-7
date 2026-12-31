(* SBC7_17872.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17872) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_00 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1LA0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1RA0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_01 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_02 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_03 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_04 : ~halts (TM_from_str "1RB0RB_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17872_05 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LF_0RE0RA_1LE0LC_1LG1RE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RF_0LE0LA_1RE0RC_1RG1LE_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17872_06 : ~halts (TM_from_str "1RB0RC_0LA---_1RD0LG_1RE1LC_1LF0RF_0LB1LD_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD0RG_1LE1RC_1RF0LF_0RB1RD_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17872_07 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LB_1LE1RG_0LF0LE_1LB1LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RB_1RE1LG_0RF0RE_1RB1RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17872_08 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF0LA_0LC0RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF0RA_0RC0LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17872_09 : ~halts (TM_from_str "1RB0RC_0LA0LA_1RD0LF_1RE---_1LC0RF_0LC1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RA_1LD0RF_1LE---_1RC0LF_0RC1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_10 : ~halts (TM_from_str "1RB0RC_0LA0LB_1LD1RE_0RC0RG_1LF0RD_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RB_1RD1LE_0LC0LG_1RF0LD_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_11 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD0LA_1LE0RG_1LB0LF_0LE---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD0RA_1RE0LG_1RB0RF_0RE---_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_12 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD1LB_1LE0RG_1LB0LF_0LE---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD1RB_1RE0LG_1RB0RF_0RE---_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_13 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD1RD_1LE0RG_1LB0LF_0LE---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD1LD_1RE0LG_1RB0RF_0RE---_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17872_14 : ~halts (TM_from_str "1RB0RC_0LA0LC_1LD1RE_0RC0RG_1LF0RD_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1RD1LE_0LC0LG_1RF0LD_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
