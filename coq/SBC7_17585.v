(* SBC7_17585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_17585_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD1LD_1RE1LG_---0RF_0LA0RG_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD1RD_1LE1RG_---0LF_0RA0LG_1RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17585_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE1LD_1LA---_1RF0LD_0RG0RE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE1RD_1RA---_1LF0RD_0LG0LE_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17585_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE1LD_1LA---_1RF0LD_0RG0RE_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE1RD_1RA---_1LF0RD_0LG0LE_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17585_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_0RG1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_0LG1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17585_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0LF_1RB1LA_0LA0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RC0RF_1LB1RA_0RA0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17585_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0RG_1RB0RF_0LD1LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0LG_1LB0LF_0RD1RF_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17585_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1RD_0LE0LC_1RG1LF_1LA---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1LD_0RE0RC_1LG1RF_1RA---_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17585_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD1LD_0LE0RF_1RD0LF_1RA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD1RD_0RE0LF_1LD0RF_1LA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17585_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF1LD_1LA---_1RB0RF_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LF1RD_1RA---_1LB0LF_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17585_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE1LD_0RA---_0LF0LA_1RE0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE1RD_0LA---_0RF0RA_1LE0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17585_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RG0LD_1LE1LE_1LA1LB_1RG0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LG0RD_1RE1RE_1RA1RB_1LG0LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17585_11 : ~halts (TM_from_str "1RB0LB_1LC1LD_0LA1RC_1LA1LE_1RD0RF_0RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RD_0RA1LC_1RA1RE_1LD0LF_0LG1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17585_12 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LG0RD_1LE1RD_1LB1RC_0LB0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RG0LD_1RE1LD_1RB1LC_0RB0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17585_13 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LF0LD_1LE0RF_1LA0LG_1RC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LC_0RF0RD_1RE0LF_1RA0RG_1LC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17585_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RG0LD_1LA1LF_1RB0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_0LG0RD_1RA1RF_1LB0LA_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
