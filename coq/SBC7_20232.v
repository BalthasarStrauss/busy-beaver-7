(* SBC7_20232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20232_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA0LD_1LE1LG_1LF1LB_1LC1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA0RD_1RE1RG_1RF1RB_1RC1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20232_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_1RE---_1RF0RA_0RG0RE_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20232_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LD_1LB0RE_1LF0RE_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RD_1RB0LE_1RF0LE_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20232_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE0LD_1LB1LG_1LF0RE_0RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE0RD_1RB1RG_1RF0LE_0LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20232_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1LB_0LF0RA_---0RF_1RA0RD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20232_05 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1LB_0LG0RA_---0RF_1RA0RD_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20232_06 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD1LD_0LE1RF_0RC1LB_---0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD1RD_0RE1LF_0LC1RB_---0LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20232_07 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE0LD_1LB0RC_1LF0RE_0RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LE0RD_1RB0LC_1RF0LE_0LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20232_08 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RE0LD_1LB0RF_0RA0RD_1LE---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LE0RD_1RB0LF_0LA0LD_1RE---_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20232_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LA0LB_1LF0RF_1RA1LG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_20232_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LE0LB_0RF1RB_0LG1LF_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_20232_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD1LB_1LA0LG_1RB0RF_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD1RB_1RA0RG_1LB0LF_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20232_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1RD_0RB0RB_1RD1LF_0LD1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20232_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RA0LD_1LA---_0LE1LF_0LB0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LA0RD_1RA---_0RE1RF_0RB0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20232_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1RC_1LD1LA_1LG1LF_---0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1LC_1RD1RA_1RG1RF_---0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
