(* SBC7_17371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17371_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_0RD0RD_1LB1RE_1LF0RA_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_0LD0LD_1RB1LE_1RF0LA_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17371_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17371_02 : ~halts (TM_from_str "1RB0RG_1LC1LA_1LE0LD_0LC---_0LF0LA_1RA0RF_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RA_1RE0RD_0RC---_0RF0RA_1LA0LF_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17371_03 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17371_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_1LB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17371_05 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17371_06 : ~halts (TM_from_str "1RB1LA_1LB0RC_0RA1LD_1RC0LE_0LF1LG_1LC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB0LC_0LA1RD_1LC0RE_0RF1RG_1RC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17371_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LC0LD_1LE1LE_1LA0LF_1LG1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RC0RD_1RE1RE_1RA0RF_1RG1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE---_0LB0LG_1RE0RE_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE---_0RB0RG_1LE0LE_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_0LF1LD_1LE0RG_0LB0LD_0RA1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0RF1RD_1RE0LG_0RB0RD_0LA1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE---_0LB0LF_1LG0LG_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE---_0RB0RF_1RG0RG_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LF_0LB1RC_1LE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RF_0RB1LC_1RE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17371_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_1LE0LG_0LF0LG_0LC---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB1RD_1RE0RG_0RF0RG_0RC---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RD1LD_1LE1LF_0LB0LD_0LG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LD1RD_1RE1RF_0RB0RD_0RG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17371_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RG1LD_1LE1LG_0LF0LD_1LA0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_0LG1RD_1RE1RG_0RF0RD_1RA0LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
