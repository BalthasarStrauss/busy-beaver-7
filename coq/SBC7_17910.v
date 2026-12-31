(* SBC7_17910.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17910) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE0RG_1LF0LB_0RA---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE0LG_1RF0RB_0LA---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17910_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_0RD0LF_1LG1RE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_0LD0RF_1RG1LE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17910_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1RC0LF_1LG1RE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1LC0RF_1RG1LE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17910_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RD_1RF0LG_---1LA_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LD_1LF0RG_---1RA_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1LG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1RG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17910_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1LG_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17910_08 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RD---_1LB1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LD---_1RB1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RF---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LF---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RF---_1LB1RG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LF---_1RB1LG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_0RF---_1LB1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_0LF---_1RB1LG_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB0RG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB0LG_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB0RG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB0LG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17910_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
