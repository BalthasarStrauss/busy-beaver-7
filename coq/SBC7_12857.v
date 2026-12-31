(* SBC7_12857.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12857) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12857_00 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RA_1LE1RD_1RB1LF_0LC0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LA_1RE1LD_1LB1RF_0RC0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0RB0LE_1LB0RF_0LD0LA_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_0LB0RE_1RB0LF_0RD0RA_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12857_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0RG0LE_1LB0RF_0LD0LA_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_0LG0RE_1RB0LF_0RD0RA_1LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12857_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0LE_1LC0RB_1RA1RD_1LG0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0LD_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0RG_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE1RF_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12857_07 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RB_0LE1LA_1LF0LC_1RC1LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LB_0RE1RA_1RF0RC_1LC1RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LG_1LA0LE_1RB1LF_0LB1LD_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RG_1RA0RE_1LB1RF_0RB1RD_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_09 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RB0LE_1LB0RF_0LD0LB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_0LB0RE_1RB0LF_0RD0RB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12857_10 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1LE_0RE0LB_1LF0RF_0LC1LA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1LD1RE_0LE0RB_1RF0LF_0RC1RA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12857_11 : ~halts (TM_from_str "1RB---_1RC0LG_1RD1RG_1LE0RC_1LF0LD_0LA1RB_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_12857_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LG0LE_1RB0LF_1LE1LA_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_1RG0RE_1LB0RF_1RE1RA_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D G [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12857_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RF0LE_1LC0RD_0RB0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RG_1LF0RE_1RC0LD_0LB0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12857_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0RD_0RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
