(* SBC7_17740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17740_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE0LD_0LC0RG_1LF0LA_0RA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE0RD_0RC0LG_1RF0RA_0LA0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17740_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17740_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC0RG_1LF0LA_0RA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC0LG_1RF0RA_0LA0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17740_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LE1LD_0LC1RG_1LF0LE_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_1RE1RD_0RC1LG_1RF0RE_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17740_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LA1RD_1LA1LE_0LG1RC_0LD0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0RA1LD_1RA1RE_0RG1LC_0RD0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17740_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA0LD_0LE---_1LF0RC_0LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA0RD_0RE---_1RF0LC_0RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17740_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0LD_1LE---_1LF1LB_1LC1LC_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0RD_1RE---_1RF1RB_1RC1RC_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17740_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17740_08 : ~halts (TM_from_str "1RB0LF_1LC1LA_0RG0LD_1RE---_1LF0RG_1RC1LB_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_0LG0RD_1LE---_1RF0LG_1LC1RB_0LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17740_09 : ~halts (TM_from_str "1RB0LF_1LC1LB_0RD0RD_0LA1RE_1LA0RB_1LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_0LD0LD_0RA1LE_1RA0LB_1RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17740_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB0RC_---0RF_1RB1RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB0LC_---0LF_1LB1LG_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17740_11 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RC1RD_1LE0RD_0RB1LG_0LE1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0LC1LD_1RE0LD_0LB1RG_0RE1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17740_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17740_13 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LA0RD_---1RE_1LA1RB_1LG0RF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RA0LD_---1LE_1RA1LB_1RG0LF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17740_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LC_0LE0RD_1LD0RF_1RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RC_0RE0LD_1RD0LF_1LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.
