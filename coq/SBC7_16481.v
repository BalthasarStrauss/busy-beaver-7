(* SBC7_16481.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16481) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_00 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_16481_01 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LE0RD_1LC0LB_1RA1LG_---0RE_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RE0LD_1RC0RB_1LA1RG_---0LE_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_02 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1LD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1RD_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_03 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1RD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1LD_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_04 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE1RF_1LF1RD_0LA---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE1LF_1RF1LD_0RA---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16481_05 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LA0RD_1RE0LC_1RF1RB_1LC1LD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1RA0LD_1LE0RC_1LF1LB_1RC1RD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_06 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LE1RD_0RE0LB_1LF1LA_0LA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1RE1LD_0LE0RB_1RF1RA_0RA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_07 : ~halts (TM_from_str "1RB1LG_0LC0LF_1RA1RD_0RE---_1LF0RF_0LA1RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_1LA1LD_0LE---_1RF0LF_0RA1LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_08 : ~halts (TM_from_str "1RB1LG_0LC0LG_0RF1RD_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RG_0LF1LD_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16481_09 : ~halts (TM_from_str "1RB1LG_0LC0LG_1LA1LD_0LE0RD_1RF0LF_1RC---_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RG_1RA1RD_0RE0LD_1LF0RF_1LC---_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16481_10 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LF0RD_1RE---_1LF0RA_1LA0LC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0RF0LD_1LE---_1RF0LA_1RA0RC_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16481_11 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=- *)
Lemma sbc7_16481_12 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RG0LD_1LE1LB_1LF1RC_1LC---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LA_1LG0RD_1RE1RB_1RF1LC_1RC---_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_13 : ~halts (TM_from_str "1RB1LG_0LC0RB_0LF0LD_0LE1LA_0RF1LB_1RG---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_0RF0RD_0RE1RA_0LF1RB_1LG---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16481_14 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RE0LD_1LE---_1RF0RA_1LC1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LB_0LE0RD_1RE---_1LF0LA_1RC1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
