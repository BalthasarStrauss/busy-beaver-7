(* SBC7_14135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_00 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE1RB_1LA1RB_1LD0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE1LB_1RA1LB_1RD0LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14135_01 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LE0RD_1LC---_1RA1LG_0LE0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RE0LD_1RC---_1LA1RG_0RE0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14135_02 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LE0RD_1LC0LD_1RA1RD_---0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14135_03 : ~halts (TM_from_str "1RB0LF_0LC1LF_1LD0RC_0LE---_1RA1LG_0LE0RF_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_1RD0LC_0RE---_1LA1RG_0RE0LF_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14135_04 : ~halts (TM_from_str "1RB0LF_0LC1LF_1LD1RD_0RE---_1LA0RF_0LG0RB_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_1RD1LD_0LE---_1RA0LF_0RG0LB_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14135_05 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RF1LD_1LE0RB_0LC1RA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_1LF1RD_1RE0LB_0RC1LA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_06 : ~halts (TM_from_str "1RB0LF_0LC1LG_---0RD_1RE0LG_1LA1RB_1LD1LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_---0LD_1LE0RG_1RA1LB_1RD1RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_07 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE---_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE---_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_08 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE---_1LA1RB_1LG1LD_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE---_1RA1LB_1RG1RD_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14135_09 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_10 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_11 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_12 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_13 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14135_14 : ~halts (TM_from_str "1RB0LF_0LC1LG_0LA0RD_1RE0LC_1LA1RB_1LD---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_0RA0LD_1LE0RC_1RA1LB_1RD---_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
