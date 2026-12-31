(* SBC7_20239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20239_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20239_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_0LC---_1LF0LA_1RE0RG_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1RD_0RC---_1RF0RA_1LE0LG_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20239_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_0LC1RB_1LF0LA_1LG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1RD_0RC1LB_1RF0RA_1RG0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20239_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LB1LG_1LB0RA_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA0RD_0RB1RG_1RB0LA_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20239_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB0LG_---0LF_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20239_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB0LG_0RA0LF_1LB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20239_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB0RF_---0LF_0LA0RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20239_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB1RB_---0LF_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20239_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB1RB_---1RA_0RC0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20239_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20239_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1LA1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20239_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_0LE1LG_0RB---_1RA0LB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20239_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RB0LD_1LE1LG_0RB---_1RA0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_20239_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RC0LD_1LE0RF_0LC1LC_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20239_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE1LD_0RD0LB_1LD0RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
