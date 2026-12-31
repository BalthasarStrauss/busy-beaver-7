(* SBC7_17710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17710_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE0LG_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE0RG_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17710_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE0LG_0LF0LA_0RB0RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE0RG_0RF0RA_0LB0LA_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17710_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA---_1RG0RE_1RF1LF_1LG0RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA---_1LG0LE_1LF1RF_1RG0LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17710_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LE_---0LE_0RF0LA_0RG1RF_1LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RE_---0RE_0LF0RA_0LG1LF_1RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17710_04 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_---0RE_1LE1LF_0RG0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_---0LE_1RE1RF_0LG0RA_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_17710_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LG0LE_1RA0RF_1RE0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RG0RE_1LA0LF_1LE0LF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B D [1] [0] [0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17710_06 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_1LF0RE_1RD1RE_---1LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_1RF0LE_1LD1LE_---1RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17710_07 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LD1RF_1LB0LE_1RA0LF_0RG---_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RD1LF_1RB0RE_1LA0RF_0LG---_0LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17710_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1RE0LB_0RF0LD_1RG0RD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1LE0RB_0LF0RD_1LG0LD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17710_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD1RG_0RE---_0LB1LF_0RC0RE_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD1LG_0LE---_0RB1RF_0LC0LE_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17710_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0LF_0LB1RG_1LA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0RF_0RB1LG_1RA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17710_11 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD1RE_0RE0LB_1LD0RF_1RE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD1LE_0LE0RB_1RD0LF_1LE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17710_12 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD1RE_1RA0LB_1LD0RF_1RE1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD1LE_1LA0RB_1RD0LF_1LE1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17710_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1LA0LE_0RD0RF_1RE---_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1RA0RE_0LD0LF_1LE---_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17710_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LG_1LA0LE_0RD0RF_1RE---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RG_1RA0RE_0LD0LF_1LE---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
