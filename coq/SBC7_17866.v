(* SBC7_17866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17866_00 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB0RG_1LF1RE_0RE1RF_1LC0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB0LG_1RF1LE_0LE1LF_1RC0RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F F C [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17866_01 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LG_1LG0LE_0RF---_1RE1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RG_1RG0RE_0LF---_1LE1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G G C [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17866_02 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LB1LG_1LG1RE_1LD0RF_---1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1RB1RG_1RG1LE_1RD0LF_---1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_17866_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1LA_0LB1LE_0LA0LC_0LG1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1RA_0RB1RE_0RA0RC_0RG1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [0;1;0] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17866_04 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD---_1LE0LD_1RA0LF_1LG1LD_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD---_1RE0RD_1LA0RF_1RG1RD_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17866_05 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17866_06 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD---_1LE0LG_1RB0LF_1LD1LD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD---_1RE0RG_1LB0RF_1RD1RD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=001010 d1a=001 *)
Lemma sbc7_17866_07 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD0LE_1LC1LG_1LD0LF_---0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD0RE_1RC1RG_1RD0RF_---0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;1;0;1;0;1] [0;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_17866_08 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD0LE_1LC1LG_1LD1LF_---0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD0RE_1RC1RG_1RD1RF_---0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17866_09 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0RA_1LB0LE_0LC0LF_1LG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0LA_1RB0RE_0RC0RF_1RG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17866_10 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0RE_0LF0LE_0LG0LC_0LB1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LE_1RD0LE_0RF0RE_0RG0RC_0RB1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17866_11 : ~halts (TM_from_str "1RB0RA_1RC1LA_1LD0RE_0LF0LE_0LG0LC_0LB1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RA_1RD0LE_0RF0RE_0RG0RC_0RB1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17866_12 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_1LE0LD_0LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_1RE0RD_0RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_17866_13 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1LE_---0LE_1LF1LF_1LG0LF_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_1RD1RE_---0RE_1RF1RF_1RG0RF_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;1;1] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17866_14 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_0RE1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_0LE1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
