(* SBC7_17374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17374_00 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0LD_0RC---_1LA0LD_0LG0RF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LF_0RE0RD_0LC---_1RA0RD_0RG0LF_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17374_01 : ~halts (TM_from_str "1RB1LD_0LC1RC_0RD0RB_1LE1LF_1LA0LG_1RC---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LC_0LD0LB_1RE1RF_1RA0RG_1LC---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_17374_02 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LF_1LE0RG_1LC1LF_0LA1RB_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RF_1RE0LG_1RC1RF_0RA1LB_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17374_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE---_1RB1LF_0LG1LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG1RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17374_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17374_05 : ~halts (TM_from_str "1RB1LD_0RC1LA_0RD1RE_1LB1LF_1LA0RC_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RA_0LD1LE_1RB1RF_1RA0LC_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17374_06 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RE_1LB1LG_1LF0LA_1LD---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LE_1RB1RG_1RF0RA_1RD---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_17374_07 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD1RF_1LE1LA_0LB---_0LG1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD1LF_1RE1RA_0RB---_0RG1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17374_08 : ~halts (TM_from_str "1RB1LD_1LB0LC_1LD1RF_1LE0LE_0LF0RC_0RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0RC_1RD1LF_1RE0RE_0RF0LC_0LA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17374_09 : ~halts (TM_from_str "1RB1LD_1LC1LG_1LE0RD_0LF1RC_0LA1RE_1RG---_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1RG_1RE0LD_0RF1LC_0RA1LE_1LG---_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17374_10 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LC_0RE0LB_1RB0LF_1LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RC_0LE0RB_1LB0RF_1RG---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17374_11 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_0LE1LG_0RA0RF_1RB---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_0RE1RG_0LA0LF_1LB---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17374_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_0LE0LF_1RA---_0LG0LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0RC_0RE0RF_1LA---_0RG0RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17374_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RF_1LE0RF_0LB0LE_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LF_1RE0LF_0RB0RE_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A E [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17374_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE0RG_1LF1LE_1RD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE0LG_1RF1RE_1LD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.
