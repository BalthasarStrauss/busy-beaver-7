(* SBC7_17584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_17584_00 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LG1LD_0RE---_1RF1LA_1LA0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RG1RD_0LE---_1LF1RA_1RA0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A G [0] [0] [1;0;0] [0] [1;0;1;0;0;0] [1;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17584_01 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LE1LD_1LB0RB_0RB0LG_0RD0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RE1RD_1RB0LB_0LB0RG_0LD0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17584_02 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LE1LD_1LB0RB_1RC0LG_0RD0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RE1RD_1RB0LB_1LC0RG_0LD0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17584_03 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LG1LD_1LE---_1LA1LB_0RA1LG_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RG1RD_1RE---_1RA1RB_0LA1RG_1LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17584_04 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD1LG_0LE1RA_1RG0LF_0LE1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LC_1RD1RG_0RE1LA_1LG0RF_0RE1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17584_05 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_1RG0RF_0LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_1LG0LF_0RA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17584_06 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RE_1LB---_0RF0LF_1RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LE_1RB---_0LF0RF_1LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17584_07 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RF_1LB1RA_0LA0LG_0RA0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LF_1RB1LA_0RA0RG_0LA0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17584_08 : ~halts (TM_from_str "1RB0LB_0RC1LG_1RD0LF_1RE---_1LE1RF_0LB1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1LD0RF_1LE---_1RE1LF_0RB1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17584_09 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_0LE0LA_1RD0RF_1RG1LA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_---1RD_0RE0RA_1LD0LF_1LG1RA_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17584_10 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RC_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17584_11 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17584_12 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RE1LD_1RE---_1RB0LF_0LC0LG_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_0LE1RD_1LE---_1LB0RF_0RC0RG_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [1] [0;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17584_13 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF0LD_0LE---_1LA0RC_0LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_0LF0RD_0RE---_1RA0LC_0RG0RF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17584_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1RG0RF_1LB1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1LG0LF_1RB1LB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
