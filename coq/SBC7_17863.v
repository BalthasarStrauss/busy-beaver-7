(* SBC7_17863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17863_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_0RE---_1LA1LB_0LE0RG_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RF0RD_0LE---_1RA1RB_0RE0LG_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17863_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA1LD_1LE0LG_0LB0LD_0LC1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0LA1RD_1RE0RG_0RB0RD_0RC1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17863_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_0LC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_0RC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17863_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17863_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17863_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17863_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_1LE---_1RB0LG_1RA0LD_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RF1RD_1RE---_1LB0RG_1LA0RD_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17863_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LG0LD_1LE0RF_0LF0LC_1RA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1RG0RD_1RE0LF_0RF0RC_1LA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17863_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17863_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17863_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA1LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA1RF_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17863_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_1LF0LA_1LG1RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_1RF0RA_1RG1LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17863_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_1LF0LA_1RB1RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_1RF0RA_1LB1LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17863_13 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LD_1LE1RF_1RB0LG_---0RC_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LA0RD_1RE1LF_1LB0RG_---0LC_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_17863_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LD_1LE1RF_1RF0LG_---0RC_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LA0RD_1RE1LF_1LF0RG_---0LC_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;1;1] 15000%N. Qed.
