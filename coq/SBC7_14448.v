(* SBC7_14448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14448_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD---_0LE0RF_1RD1RF_1LA0RG_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14448_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0LB_1LE1RA_1LF1RA_0RC1RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14448_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RB_1RE1RF_0LD---_0LA1RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14448_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD0RD_0LE---_1RF1LF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14448_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LB_1LD1LE_---0LA_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RB_1RD1RE_---0RA_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14448_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LB_1LE---_1LE1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RB_1RE---_1RE1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_14448_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LC_0LE0LC_1LF---_1RB1LA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RC_0RE0RC_1RF---_1LB1RA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_14448_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LC_0LE0LC_1LF---_1RB1LA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RC_0RE0RC_1RF---_1LB1RA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14448_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1RD_0RB1RE_1LD1RF_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14448_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1RD_0RB1RE_1RF0LD_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14448_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1RD_0RB1RE_1RF0LG_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14448_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LC1RD_0RB1RE_1RF1RF_0LA---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14448_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD---_0RB1RE_1LA1LE_0RA0LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD---_0LB1LE_1RA1RE_0LA0RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14448_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LB_0LE0RD_1LA---_0RC0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RB_0RE0LD_1RA---_0LC0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14448_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LB_0LE0RD_1LA---_0RC0LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RB_0RE0LD_1RA---_0LC0RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
