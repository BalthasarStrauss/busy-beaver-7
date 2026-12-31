(* SBC7_17467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17467_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE1RB_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE1LB_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17467_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0RF_---0LF_1LB0LC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0LF_---0RF_1RB0RC_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17467_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_1LF1RE_1LC1RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_1RF1LE_1RC1LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17467_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_1LF1RE_1LC1RD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_1RF1LE_1RC1LD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17467_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE0RG_1LF1RD_1RF1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE0LG_1RF1LD_1LF1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17467_05 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0LB_0LB1RG_---1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0RB_0RB1LG_---1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17467_06 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD1RD_0RE---_1LF1RF_1LB0LG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD1LD_0LE---_1RF1LF_1RB0RG_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17467_07 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD1RE_0RC0RF_1LB0RD_0LB0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD1LE_0LC0LF_1RB0LD_0RB0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17467_08 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD---_1RE0LE_0LB1RF_0RG0LD_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD---_1LE0RE_0RB1LF_0LG0RD_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17467_09 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD0LE_1RE---_0LB1RF_0RG1RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD0RE_1LE---_0RB1LF_0LG1LG_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17467_10 : ~halts (TM_from_str "1RB0LC_1LA1RC_1LD1LE_1LA0LG_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LC_1RD1RE_1RA0RG_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17467_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RF_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LF_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17467_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_1RE0LB_1LB0RC_0RE1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_1LE0RB_1RB0LC_0LE1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17467_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LC_0LE1LG_0RA---_0RD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RC_0RE1RG_0LA---_0LD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17467_14 : ~halts (TM_from_str "1RB0LC_1LB0RC_0LE1RD_1LE0RG_1RB0LF_1LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RB0LC_0RE1LD_1RE0LG_1LB0RF_1RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
