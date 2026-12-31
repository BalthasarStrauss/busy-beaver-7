(* SBC7_17440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17440_00 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE0RF_1LB0LG_0LA1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE0LF_1RB0RG_0RA1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17440_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RD_1LE1RF_1LB0LG_1RC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LD_1RE1LF_1RB0RG_1LC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17440_02 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD0RG_1LE1RF_0LB0LE_1RC1LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD0LG_1RE1LF_0RB0RE_1LC1RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17440_03 : ~halts (TM_from_str "1RB1LD_1RC0LA_0RD1RA_1LE0RF_0LB0LE_0LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RA_0LD1LA_1RE0LF_0RB0RE_0RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A E [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17440_04 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RF_1LC1LE_1LB0LG_1RC1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA0LF_1RC1RE_1RB0RG_1LC1LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17440_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD---_0LB1LG_1LA1LF_1RG0RE_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD---_0RB1RG_1RA1RF_1LG0LE_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17440_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LF1LE_0RA1RB_1RD0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RF1RE_0LA1LB_1LD0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17440_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0LE_0LE1LB_1LA1LE_0RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0RE_0RE1RB_1RA1RE_0LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17440_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RG_1LE0RG_0LB0LE_0LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LG_1RE0LG_0RB0RE_0RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=1 *)
Lemma sbc7_17440_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_0LE1LB_1LA1LE_0RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_0RE1RB_1RA1RE_0LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [0] [1] [1;0;0;1] [1;0;1;0] [0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17440_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LF_---0LE_1LC1LG_0RF1RB_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RF_---0RE_1RC1RG_0LF1LB_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17440_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LF_0LC0LE_1RE1LD_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RF_0RC0RE_1LE1RD_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17440_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LC_0LC0LE_0RD---_0RG1LF_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RC_0RC0RE_0LD---_0LG1RF_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17440_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1LE_0LC0LA_1LG0RD_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1RE_0RC0RA_1RG0LD_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17440_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
