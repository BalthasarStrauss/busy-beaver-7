(* SBC7_17704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17704_00 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0RG0RF_0LA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0LG0LF_0RA0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17704_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1LB1RA_0LA0LC_0RG1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LF_1RB1LA_0RA0RC_0LG1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17704_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17704_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RD_1LB1RB_0LB1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1LD1LD_1RB1LB_0RB1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17704_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD0LG_1RE---_1LA1RG_0LC0RA_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD0RG_1LE---_1RA1LG_0RC0LA_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17704_05 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RD_0LE0RA_0RA1LF_1RA---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LD_0RE0LA_0LA1RF_1LA---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17704_06 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LF_1RE---_1LE1RF_0LB1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RF_1LE---_1RE1LF_0RB1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17704_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LG1LD_1RE1RE_1LF0RF_1RD0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_0RG1RD_1LE1LE_1RF0LF_1LD0RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17704_08 : ~halts (TM_from_str "1RB0LB_1LC---_0RF0LD_1LE0LA_1LC0RG_1LG1RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0LF0RD_1RE0RA_1RC0LG_1RG1LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_17704_09 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0RA0RF_0LF0LA_1RE0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RE1RD_0LA0LF_0RF0RA_1LE0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A D [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_17704_10 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RD1RD_1LF1RE_0RC1LG_---0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1LD1LD_1RF1LE_0LC1RG_---0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [1] [1;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17704_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RB1RE_1RG1RF_1LC0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LB1LE_1LG1LF_1RC0RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17704_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RC1LD_1LA---_1RB0RF_1RG1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LC1RD_1RA---_1LB0LF_1LG1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17704_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RE0LD_0LC0LF_1RA1LG_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LE0RD_0RC0RF_1LA1RG_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17704_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB0RF_1RF1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB0LF_1LF1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
