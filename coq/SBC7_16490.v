(* SBC7_16490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16490_00 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_01 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RD0RB_0RE0LF_1LF0RB_0LA---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1LD0LB_0LE0RF_1RF0LB_0RA---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16490_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RE0LD_1RC---_1LF0LA_1RB1LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1LE0RD_1LC---_1RF0RA_1LB1RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_03 : ~halts (TM_from_str "1RB1LG_0LC0RG_0LA0RD_0LE0LB_0RF---_1LA0RC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_0RA0LD_0RE0RB_0LF---_1RA0LC_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_04 : ~halts (TM_from_str "1RB1LG_0LC0RG_0LA0RD_0LE0LB_0RF---_1LA0RF_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_0RA0LD_0RE0RB_0LF---_1RA0LF_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_05 : ~halts (TM_from_str "1RB1LG_0LC0RG_0LA0RD_1LE0LB_0RF---_0RC1LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_0RA0LD_1RE0RB_0LF---_0LC1RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_06 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0LE---_0RF1LB_1LA0RF_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_1LF0RD_0RE---_0LF1RB_1RA0LF_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_07 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_08 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_09 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_10 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_11 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_12 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16490_13 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16490_14 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_0RE0RG_1LF1RF_1LC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RB_1LD1RA_0LE0LG_1RF1LF_1RC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
