(* SBC7_16466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16466_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_1LE1LF_0LF0LA_0LB0RF_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_1RE1RF_0RF0RA_0RB0LF_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16466_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_1LE1LF_0LF0LA_0LB0RF_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_1RE1RF_0RF0RA_0RB0LF_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_16466_02 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RA_1LE0RE_0LB0LA_0LC0LE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LA_1RE0LE_0RB0RA_0RC0RE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_16466_03 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1LE0RA_1RA0LF_0RB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16466_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RB_1RE1LC_1LA---_1LG1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LB_1LE1RC_1RA---_1RG1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16466_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1LA_1RE1LD_1RD0LC_0LG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1RA_1LE1RD_1LD0RC_0RG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16466_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE0LA_0LD---_1LB0LA_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16466_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE0LA_0LD---_1LB1LD_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16466_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE0LA_0LF---_1LB0LA_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16466_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE1RE_0LF---_1LB0LA_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001011 d1a=- *)
Lemma sbc7_16466_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA1LC_0LG1LC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA1RC_0RG1RC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001011 d1a=- *)
Lemma sbc7_16466_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LF_1LE0RA_1LA1LG_0LD1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RF_1RE0LA_1RA1RG_0RD1RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16466_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0RD_1RE1RA_1LD---_1LG1RG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16466_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RG_0LE---_1LA1LF_1RE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16466_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD1RG_0LE---_1RD1LA_0LC0LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
