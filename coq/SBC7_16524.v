(* SBC7_16524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_00 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RA_1LE1RF_1RC0LD_1LE0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_01 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RA_1RC0LE_1LD1RF_1LD0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16524_02 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0LC_1LE0RG_1LF---_1RB1RC_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16524_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0LE_0LE0RG_1LF0RC_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16524_04 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LC0LD_1RB0LE_1LF1RC_1LD1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16524_05 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD---_0RE0LB_1LF1RD_0LA0LF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD---_0LE0RB_1RF1LD_0RA0RF_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16524_06 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RE_0RE0LF_1LF0LB_0LA---_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1LE_0LE0RF_1RF0RB_0RA---_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16524_07 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1RE---_1LF1LG_1RC0LE_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_08 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD0LA_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_0LD0RA_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_09 : ~halts (TM_from_str "1RB1LG_0RC0RB_0RD1LC_1LE0LA_0LF1LG_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_0LD1RC_1RE0RA_0RF1RG_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_16524_10 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RB_1LE0LC_1LA0LF_0LA---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD1LB_1RE0RC_1RA0RF_0RA---_0RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_11 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD0LA_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD0RA_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_12 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_0LF1RC_1RD---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_0RF1LC_1LD---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16524_13 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LA_1LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RA_1RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16524_14 : ~halts (TM_from_str "1RB1LG_0RC0RC_0RD1LA_1LE0LA_1LF1LA_1RC---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LC_0LD1RA_1RE0RA_1RF1RA_1LC---_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
