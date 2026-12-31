(* SBC7_17607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RF0LD_1LA0RB_0LC0LG_1RB1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LF0RD_1RA0LB_0RC0RG_1LB1LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA0RG_0LF1LC_0RA0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA0LG_0RF1RC_0LA0RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA1RC_0LC1LF_0LG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA1LC_0RC1RF_0RG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17607_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_0LG0RB_1RA1LD_0LE---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_0RG0LB_1LA1RD_0RE---_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA1RD_1LA0LC_1LD0LG_1RB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA1LD_1RA0RC_1RD0RG_1LB0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17607_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_0LB1RE_0LC1LG_1LE0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_0RB1LE_0RC1RG_1RE0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17607_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1RC_0LF1LE_0LG0LD_0RA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1LC_0RF1RE_0RG0RD_0LA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17607_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LA1RD_1LF0RB_1LD---_1LC0LF_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RA1LD_1RF0LB_1RD---_1RC0RF_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE0RD_0LA0RB_1LF---_1RC0LD_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE0LD_0RA0LB_1RF---_1LC0RD_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17607_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA0LD_0RE---_0LB1LF_0LG0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LA0RD_0LE---_0RB1RF_0RG0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17607_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD1RC_1LA0LF_1LD1LD_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD1LC_1RA0RF_1RD1RD_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_11 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17607_12 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_0LG0LA_1LB1LC_0RE0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_0RG0RA_1RB1RC_0LE0LC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17607_13 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LD_1LA1LF_1RB0RE_---0LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RD_1RA1RF_1LB0LE_---0RG_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17607_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RF_1LB0RF_1LF0RF_0LG1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LF_1RB0LF_1RF0LF_0RG1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
