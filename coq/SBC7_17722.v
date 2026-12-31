(* SBC7_17722.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17722) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17722_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17722_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RB0LD_1LE1LB_1LC0LG_1RB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1LB0RD_1RE1RB_1RC0RG_1LB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17722_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA0RD_0LC1LE_1LF0RA_1LC---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA0LD_0RC1RE_1RF0LA_1RC---_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17722_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LF1RD_0RG0LE_0LB0RC_1RG---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RF1LD_0LG0RE_0RB0LC_1LG---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17722_04 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LG1LD_0RE0LF_1LF1RD_0LB0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RG1RD_0LE0RF_1RF1LD_0RB0LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17722_05 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE0LD_1LB0RC_---0RF_1RB1RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE0RD_1RB0LC_---0LF_1LB1LG_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17722_06 : ~halts (TM_from_str "1RB0LD_1LC1LC_0RE1LD_1LB1LA_1RG0RF_---1RE_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RC_0LE1RD_1RB1RA_1LG0LF_---1LE_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17722_07 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LA1LD_1LE0RA_1LA1LG_0LD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0RA1RD_1RE0LA_1RA1RG_0RD1LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17722_08 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RF1RA_1RA0LE_1LB1LC_0RE0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1LF1LA_1LA0RE_1RB1RC_0LE0LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17722_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RE0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17722_10 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1LF_1LG1LE_1RF0RD_1LA0RE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA1RF_1RG1RE_1LF0LD_1RA0LE_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17722_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RD_0LA1LE_0LF1LG_0LG0LG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LD_0RA1RE_0RF1RG_0RG0RG_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17722_12 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RE_1LG1RE_0RF0LC_1RC1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LE_1RG1LE_0LF0RC_1LC1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17722_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LB_0LC1LF_0LA1LF_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1RB_0RC1RF_0RA1RF_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17722_14 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_0RC0RB_1LF0LG_1LC1LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_0LC0LB_1RF0RG_1RC1RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
