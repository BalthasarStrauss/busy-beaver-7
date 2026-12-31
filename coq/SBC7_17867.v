(* SBC7_17867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17867_00 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD0LA_1RF1LE_0LA1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD0RA_1LF1RE_0RA1RF_0RD0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17867_01 : ~halts (TM_from_str "1RB0RB_0LB1LC_0LD0LA_1LE0RF_0RD1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RB1RC_0RD0RA_1RE0LF_0LD1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17867_02 : ~halts (TM_from_str "1RB0RB_0LC---_0LF1RD_0RE0LE_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_0RF1LD_0LE0RE_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17867_03 : ~halts (TM_from_str "1RB0RB_0LC---_0LF1RD_0RE0LF_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_0RF1LD_0LE0RF_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17867_04 : ~halts (TM_from_str "1RB0RB_0LC---_0LF1RD_0RE0RB_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC---_0RF1LD_0LE0LB_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17867_05 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RF1LA_0RC1LE_0LC1LE_0RG---_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RD_1LF1RA_0LC1RE_0RC1RE_0LG---_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17867_06 : ~halts (TM_from_str "1RB0RB_0LC0LD_1RF1LA_0RC1LE_0LC1LE_0RG---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RD_1LF1RA_0LC1RE_0RC1RE_0LG---_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17867_07 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LE0RD_1RC1LD_0LG1LF_1LB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1RE0LD_1LC1RD_0RG1RF_1RB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17867_08 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LE0RD_1RC1LD_1LG1LF_1LB1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RF_1RE0LD_1LC1RD_1RG1RF_1RB1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17867_09 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RE0LD_1LE1LF_1RD0LB_---1LB_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LG_1LE0RD_1RE1RF_1LD0RB_---1RB_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17867_10 : ~halts (TM_from_str "1RB0RB_0LC1LE_---1LD_1RE1RF_0LD0LB_1RG1LA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1RE_---1RD_1LE1LF_0RD0RB_1LG1RA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17867_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1LD_1LE0LC_1RA0LD_1RE---_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1RD_1RE0RC_1LA0RD_1LE---_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17867_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1LD_1LE0LC_1RA0LD_1RE---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1RD_1RE0RC_1LA0RD_1LE---_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17867_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1LD_1LE0LC_1RA0LD_1RE---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1RD_1RE0RC_1LA0RD_1LE---_1LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17867_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1LD_1LE0LC_1RA0LD_1RE---_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1RD_1RE0RC_1LA0RD_1LE---_1LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
