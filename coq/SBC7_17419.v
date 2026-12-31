(* SBC7_17419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17419_00 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LF_0RA1RA_0LC1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RF_0LA1LA_0RC1LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_01 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB1LG_1LE1RA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RF_1LE0RD_1RB1RG_1RE1LA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17419_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LC_1RE1LF_1RF0LE_0RA0LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1RD0RC_1LE1RF_1LF0RE_0LA0RB_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE0LG_1LF0LC_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE0RG_1RF0RC_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17419_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LF_1LB0LG_1LD1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RF_1RB0RG_1RD1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17419_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_1LF0LG_1LD1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_1LB0RE_1RF0RG_1RD1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LB_1LC1LF_1RF0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RB_1RC1RF_1LF0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RB0LD_1LE1LG_1LC0LF_0LC---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LB0RD_1RE1RG_1RC0RF_0RC---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17419_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC1RE_1LF0LA_1LG1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC1LE_1RF0RA_1RG1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17419_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LG1LD_1LE---_0LF0LB_0RA0RA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_0RG1RD_1RE---_0RF0RB_0LA0LA_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17419_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA1LF_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA1RF_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17419_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_1LE---_0LF0LB_0RA0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RG1RD_1RE---_0RF0RB_0LA0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D B [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_12 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RF0LD_0LE0RE_0RC0LB_1LE0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_1LF0RD_0RE0LE_0LC0RB_1RE0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1LA0LA_1LD0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1RA0RA_1RD0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17419_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LF_1RA0RD_0LA0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_---0RD_1RE1RF_1LA0LD_0RA0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
