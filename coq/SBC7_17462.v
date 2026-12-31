(* SBC7_17462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17462_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RD_0LE0RE_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LD_0RE0LE_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17462_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RF_1LE---_0LA0RA_0LA1RB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LF_1RE---_0RA0LA_0RA1LB_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17462_02 : ~halts (TM_from_str "1RB0LB_0RC1RC_1LD0RD_0LE0RE_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LC_1RD0LD_0RE0LE_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=1 *)
Lemma sbc7_17462_03 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD1RG_1LE0LF_1RA0LD_1RD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD1LG_1RE0RF_1LA0RD_1LD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [0] [0] [1] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [1;0;1;1;1;0] [1] [1;1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17462_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LD1RC_---1LE_1RF1RF_1LG0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_0RD1LC_---1RE_1LF1LF_1RG0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17462_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LG1LD_1RE1RE_1LF0RF_1RD0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_0RG1RD_1LE1LE_1RF0LF_1LD0RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B C [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17462_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_0LE0LA_1RD0RF_1RG1LA_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_---1RD_0RE0RA_1LD0LF_1LG1RA_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17462_07 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF0LD_1LE---_1RF1RA_1RB0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_0LF0RD_1RE---_1LF1LA_1LB0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17462_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_0RG1RE_1RG0RF_0LA1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_0LG1LE_1LG0LF_0RA1LB_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17462_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RA0LD_0LC1LE_1LF1LG_1LB0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1LA0RD_0RC1RE_1RF1RG_1RB0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17462_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RF1LD_1LA---_0RG0LC_1RE0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0LF1RD_1RA---_0LG0RC_1LE0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17462_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA0LD_0RB---_1RB0RF_0RG1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA0RD_0LB---_1LB0LF_0LG1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17462_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA---_1RF1LD_0RB0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA---_1LF1RD_0LB0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17462_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1RD_---0LE_1RG1LF_1LA---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1LD_---0RE_1LG1RF_1RA---_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17462_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA1LB_1RG0LF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA1RB_1LG0RF_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
