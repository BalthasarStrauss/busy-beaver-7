(* SBC7_17433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17433_00 : ~halts (TM_from_str "1RB1LB_0LC0LA_0LE0LD_1LC---_1LF0RF_1RE0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RA_0RE0RD_1RC---_1RF0LF_1LE0LG_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17433_01 : ~halts (TM_from_str "1RB1LB_0LC0LC_1LD0RD_1RE1LF_1LA0RA_0LG---_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_1RD0LD_1LE1RF_1RA0LA_0RG---_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17433_02 : ~halts (TM_from_str "1RB1LB_0LC0LD_0RD1LC_1RE0RB_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RD_0LD1RC_1LE0LB_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17433_03 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1LB---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1RB---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17433_04 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE1LB_1LB1LA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE1RB_1RB1RA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17433_05 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_0RE1LC_1LC1LA_0LG---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_0LE1RC_1RC1RA_0RG---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17433_06 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LF0RD_1RE0RF_1LB0LD_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RF0LD_1LE0LF_1RB0RD_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17433_07 : ~halts (TM_from_str "1RB1LB_0LC0RA_0LG1LD_0RD0RE_0RF---_1LB1LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LA_0RG1RD_0LD0LE_0LF---_1RB1RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17433_08 : ~halts (TM_from_str "1RB1LB_0LC0RC_1RF1LD_1LE---_1LF0RA_1RG0LF_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LC_1LF1RD_1RE---_1RF0LA_1LG0RF_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17433_09 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LE1RD_1LE1RB_0RD1LF_0LG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LE_0RE1LD_1RE1LB_0LD1RF_0RG---_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17433_10 : ~halts (TM_from_str "1RB1LB_0RC---_1LD1RC_0LA0LE_1LF1RB_1RC0LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_1RD1LC_0RA0RE_1RF1LB_1LC0RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17433_11 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD0RA_1LE0LG_0LA0LF_1LC1LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD0LA_1RE0RG_0RA0RF_1RC1RD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17433_12 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_0LE0LD_1RB0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_0RE0RD_1LB0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17433_13 : ~halts (TM_from_str "1RB1LB_0RC0RC_1LD1RA_1LE1LF_0LA0RF_0LB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LC_1RD1LA_1RE1RF_0RA0LF_0RB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17433_14 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LE0RD_1RC1LD_---1LF_1LG0LA_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_1RE0LD_1LC1RD_---1RF_1RG0RA_0LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
