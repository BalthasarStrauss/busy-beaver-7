(* SBC7_17676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17676_00 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB1LA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB1RA_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17676_01 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0LC_1RE1LA_0RF---_1LB1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0RC_1LE1RA_0LF---_1RB1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_17676_02 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0RB_0RE1LF_1LC0RC_0LA---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0LB_0LE1RF_1RC0LC_0RA---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17676_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LA1LD_1LA0RC_1LF0RD_0LD---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_0RA1RD_1RA0LC_1RF0LD_0RD---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17676_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA0LD_1LE0RC_1RF0LB_1LC1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA0RD_1RE0LC_1LF0RB_1RC1LF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17676_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LA1RD_0LE1LF_---1LC_1LG0RC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RA1LD_0RE1RF_---1RC_1RG0LC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17676_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1LE1LD_0LE0RD_1LA0LD_0RG---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1RE1RD_0RE0LD_1RA0RD_0LG---_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17676_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE0RD_1LB1RB_0LE1LA_1RC---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LE0LD_1RB1LB_0RE1RA_1LC---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17676_08 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17676_09 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LF0RD_1RE0RB_0LB0RB_1LA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LC_1RF0LD_1LE0LB_0RB0LB_1RA1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17676_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_---0LD_1RE1RE_1LB1RF_0RE1LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_---0RD_1LE1LE_1RB1LF_0LE1RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17676_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1LD_0LE1LG_0RA0RA_1RA0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_---1RD_0RE1RG_0LA0LA_1LA0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17676_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_---1LD_0LE1LG_0RA0RD_1RA0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_---1RD_0RE1RG_0LA0LD_1LA0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17676_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17676_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_0RG0LD_0RE1LB_0LF1RC_1LD1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_0LG0RD_0LE1RB_0RF1LC_1RD1RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
