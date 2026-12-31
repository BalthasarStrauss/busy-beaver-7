(* SBC7_17366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17366_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17366_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC0LG_0RF0LA_1RB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC0RG_0LF0RA_1LB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17366_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC1LF_0RF---_0RG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC1RF_0LF---_0LG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_17366_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_0LE0LA_1RD0RF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RB_0RE0RA_1LD0LF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17366_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LB0LD_1LE---_1RB1LG_0LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_0RB0RD_1RE---_1LB1RG_0RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17366_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RF1LD_0LE---_1LF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LF1RD_0RE---_1RF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17366_06 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LE1LD_0LC1RG_1LF0LA_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RE1RD_0RC1LG_1RF0RA_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_17366_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA1RD_1LC0RE_0RC1LG_1LE1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA1LD_1RC0LE_0LC1RG_1RE1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17366_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LA0RA_0LD1LC_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1LE0RD_1RA0LA_0RD1RC_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17366_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_0LE---_1LF0RC_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_0RE---_1RF0LC_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17366_10 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RF_1LE0LD_1LA1LG_0RB0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LF_1RE0RD_1RA1RG_0LB0LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17366_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_1LF1LE_0RA0LD_0LG---_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_1RF1RE_0LA0RD_0RG---_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17366_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17366_13 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_0LE0RB_1LB1LF_1RD0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RG_0RE0LB_1RB1RF_1LD0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17366_14 : ~halts (TM_from_str "1RB0LF_1RC1LA_1LD1RE_1LB0LD_0RB0RG_1LD0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RA_1RD1LE_1RB0RD_0LB0LG_1RD0LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
