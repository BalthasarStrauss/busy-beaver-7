(* SBC7_17383.v — 13 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17383_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_0RG0LF_0LC0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_0LG0RF_0RC0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17383_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LA_1LA1LE_1RG0LF_1RD0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RA_1RA1RE_1LG0RF_1LD0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17383_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LE1RB_0LB0LG_0RB1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RE1LB_0RB0RG_0LB1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17383_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LC_1RA0LE_1RG1LB_---1RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RC_1LA0RE_1LG1RB_---1LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17383_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0LG_1LE0RA_1LC1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0RG_1RE0LA_1RC1RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17383_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0LG_1LE0RA_1LC1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0RG_1RE0LA_1RC1RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17383_06 : ~halts (TM_from_str "1RB1RF_0LC0LF_1LE1LD_0LE---_1RF1LB_1LE0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RF_1RE1RD_0RE---_1LF1RB_1RE0LG_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17383_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE0RA_1LC1LG_0LD0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_1RE0LA_1RC1RG_0RD0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17383_08 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LE---_0LF0LB_1RB0LC_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RE---_0RF0RB_1LB0RC_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_17383_09 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RA1LD_0LE---_0LF1LA_1LC1RB_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0LC_0LA1RD_0RE---_0RF1RA_1RC1LB_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F C [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17383_10 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_1LE0LC_1LF1LB_0RA0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_1RE0RC_1RF1RB_0LA0LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_17383_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_0LE0LF_1RF0RA_0LE0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_0RE0RF_1LF0LA_0RE0LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17383_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LE0LD_0LC1LF_1RB0LE_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RD_1RE0RD_0RC1RF_1LB0RE_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
