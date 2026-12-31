(* SBC7_17818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17818_00 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LE0RD_---1RC_1LF1RE_0RA1LG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RG_1RE0LD_---1LC_1RF1LE_0LA1RG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17818_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD0LG_1LE1LD_1RB0LC_---0RA_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD0RG_1RE1RD_1LB0RC_---0LA_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17818_02 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LF1LD_1LE---_1LA1LB_0RF1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RF1RD_1RE---_1RA1RB_0LF1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17818_03 : ~halts (TM_from_str "1RB0LB_0LC0RB_1LF1LD_1LE---_1LA1LB_0RG0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1RF1RD_1RE---_1RA1RB_0LG0LG_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17818_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE0RD_1LB1RB_1LF1LA_---1LA_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE0LD_1RB1LB_1RF1RA_---1RA_0LE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17818_05 : ~halts (TM_from_str "1RB0LB_0LC1LA_0LF1LD_1RE---_1LF0RD_0RA0RG_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_0RF1RD_1LE---_1RF0LD_0LA0LG_1RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17818_06 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RC_1LE0LA_1LB0LF_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LC_1RE0RA_1RB0RF_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17818_07 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RC_1LE0LA_1LB0LF_---0LG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LC_1RE0RA_1RB0RF_---0RG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_17818_08 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_1LB0RF_0LA0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_1RB0LF_0RA0LG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17818_09 : ~halts (TM_from_str "1RB0LB_0RC1LE_0LD1RE_1RC1LB_0RF0LF_1RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_0RD1LE_1LC1RB_0LF0RF_1LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17818_10 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LB1RD_1LB1RB_0LB1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RE_1RB1LD_1RB1LB_0RB1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17818_11 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_0LE0LA_1RD0RF_1RG0LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA1RC_---1RD_0RE0RA_1LD0LF_1LG0RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17818_12 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17818_13 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF0LD_0LE---_1LA0RG_0LG0LF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_0LF0RD_0RE---_1RA0LG_0RG0RF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17818_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RB1RE_1RG0RF_0LD1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LB1LE_1LG0LF_0RD1LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
