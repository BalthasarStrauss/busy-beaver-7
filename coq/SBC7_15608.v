(* SBC7_15608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RA_0LB0LF_1RB1LA_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LA_0RB0RF_1LB1RA_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RA_0LB0LF_1RB1LA_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LA_0RB0RF_1LB1RA_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RA_0LB0LF_1RB1LE_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LA_0RB0RF_1LB1RE_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RA_0LB0LF_1RB1LE_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LA_0RB0RF_1LB1RE_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15608_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RE_0LE0LB_1RF0LC_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LE_0RE0RB_1LF0RC_0LG0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15608_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RE_0LE0LG_1RF0LC_0RC0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LE_0RE0RG_1LF0RC_0LC0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15608_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RF_1RE0RA_0RC1RB_0LG0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LC_0LF1LA_0RA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RC_0RF1RA_0LA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LA_0RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RA_0LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LA_1RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RA_1LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LE_0RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RE_0LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LE_1RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RE_1LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15608_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LD_0LB0LF_1RB1LA_0RD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RD_0RB0RF_1LB1RA_0LD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LD_0LB0LF_1RB1LA_1LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RD_0RB0RF_1LB1RA_1RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15608_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LD_0LB0LF_1RB1LA_1LC0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RD_0RB0RF_1LB1RA_1RC0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
