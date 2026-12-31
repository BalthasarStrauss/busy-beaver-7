(* SBC7_20422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20422_00 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LC0LD_0LF1RE_0RF---_1RD1LA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20422_01 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_0LE1LE_1LB0LF_1LB---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20422_02 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RA_1RD1LE_---0LF_1LB0LF_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20422_03 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LE_1RF0LC_0LB---_0LD0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20422_04 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RE_0LE0LG_1LA1LF_---0LD_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20422_05 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD0RF_1LE1LB_0LD0LD_1RA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20422_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1LE_1LB1RE_0RF0LB_0RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20422_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1LE_1LD1RE_0RF0LB_0RA0RF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20422_08 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD1RA_0RE0RC_1RF0LF_1LE1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20422_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1LF0RE_0RA0LB_1RF0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20422_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0RE1LE_1RA0LF_1LE0LD_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20422_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0RE1LE_1RA0LF_1LG0LD_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20422_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_0RE1LE_1RA0LF_1RC0LD_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_20422_13 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD---_1LF1LE_0RA0LD_0RA0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_0RD---_1RF1RE_0LA0RD_0LA0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20422_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_0RD0LA_1LE0RE_0LB0LF_0RB---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_0LD0RA_1RE0LE_0RB0RF_0LB---_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
