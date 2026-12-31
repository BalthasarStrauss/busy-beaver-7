(* SBC7_17854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=101 *)
Lemma sbc7_17854_00 : ~halts (TM_from_str "1RB0LG_1LC1RG_---0LD_0LE1LF_1RA0LG_1LA0LC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_---0RD_0RE1RF_1LA0RG_1RA0RC_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_17854_01 : ~halts (TM_from_str "1RB0LG_1LC1RG_---1LD_0LE0RD_1LF0LG_1LA0LC_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LG_---1RD_0RE0LD_1RF0RG_1RA0RC_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_17854_02 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0LA_1LE1LD_1RF1LG_1RA0LF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0RA_1RE1RD_1LF1RG_1LA0RF_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17854_03 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LE0LD_0LA0LA_0RE0RB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1RE0RD_0RA0RA_0LE0LB_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17854_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RG_1RC0LE_0RA1LF_0LA0RF_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LG_1LC0RE_0LA1RF_0RA0LF_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17854_05 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RE_1LB0LD_0LE0RF_1RB---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LE_1RB0RD_0RE0LF_1LB---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17854_06 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RE_1LB0LD_0LE0RF_1RB---_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LE_1RB0RD_0RE0LF_1LB---_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17854_07 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RG_---0LE_0RA1LF_0LA0RF_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LG_---0RE_0LA1RF_0RA0LF_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17854_08 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD0RG_1LF1LE_---0LD_0LA0LA_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD0LG_1RF1RE_---0RD_0RA0RA_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17854_09 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_0RC0RB_1LF1LG_1LC1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD1LA_0LC0LB_1RF1RG_1RC1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=011011 d1a=01 *)
Lemma sbc7_17854_10 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1RG_---0LE_0LA1LF_1LB0LD_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1LG_---0RE_0RA1RF_1RB0RD_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_17854_11 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB0LE_1RE1RC_1LF0RA_1LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_0RB0RE_1LE1LC_1RF0LA_1RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17854_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD---_1LA1LD_0RF0LE_1RB0LD_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD---_1RA1RD_0LF0RE_1LB0RD_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17854_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD---_0LB1LE_1LA0RD_1LG0RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD---_0RB1RE_1RA0LD_1RG0LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17854_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD1LF_---1LE_1LA1RC_1LC0RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD1RF_---1RE_1RA1LC_1RC0LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G E [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
