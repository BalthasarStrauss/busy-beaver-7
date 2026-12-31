(* SBC7_17620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17620_00 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_---0RB_1LA1LF_0LE0LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_---0LB_1RA1RF_0RE0RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17620_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_---0RB_1LA1LF_0LE0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_---0LB_1RA1RF_0RE0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17620_02 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RC---_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LC---_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17620_03 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RC---_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LC---_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17620_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0LE0RF_0LC0RF_1RA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RC_0RE0LF_0RC0LF_1LA---_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17620_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE1LD_1LA---_0LF1RE_0LB0RA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE1RD_1RA---_0RF1LE_0RB0LA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17620_06 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_1RE1LA_0LB---_0RA1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_1LE1RA_0RB---_0LA1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17620_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_1LE0LD_0LA0LA_0RE0RB_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LF_1RE0RD_0RA0RA_0LE0LB_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17620_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1RE_1LB0LD_0LE1RF_0LG---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1LE_1RB0RD_0RE1LF_0RG---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17620_09 : ~halts (TM_from_str "1RB0LG_1RC0LC_1LD1RG_---0LE_0RA1LF_0LA0RD_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RC_1RD1LG_---0RE_0LA1RF_0RA0LD_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17620_10 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_0LA0RB_1LF1LD_1LC1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0RE_1RD1LA_0RA0LB_1RF1RD_1RC1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17620_11 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_17620_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_1LA1LE_1LA1LC_0RA0LF_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_1RA1RE_1RA1RC_0LA0RF_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17620_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LF_1LA1LE_1RC1LD_---1RB_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RF_1RA1RE_1LC1RD_---1LB_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17620_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_0RC0LE_1LA1LF_0RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_0LC0RE_1RA1RF_0LB---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
