(* SBC7_17080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17080_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_1RA1RG_---0LF_0LA0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17080_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LC_0LF---_1RG0RA_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17080_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LC_0LF---_1RG0RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17080_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LE_---1RA_0RG0LB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17080_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA1RB_0LG1RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17080_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE0LD_0LC---_1LF0LA_1RE0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE0RD_0RC---_1RF0RA_1LE0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17080_06 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_0LC0LG_1LF0LA_1LG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1RD_0RC0RG_1RF0RA_1RG0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=11010 d1=11110 d1a=- *)
Lemma sbc7_17080_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LF0LD_0RE1LD_1RA0LB_0LD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;1;0] [1;1;1;1;0] [0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17080_08 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_0LB1RB_1RA1RD_0RE0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17080_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB0LF_---1RA_1LG0RC_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17080_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LB1RB_---1RA_0RC0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17080_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LC1RB_1RB---_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17080_12 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA0LD_1LC1RD_1RB---_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17080_13 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RA1RD_0RE1LD_---0LF_1LB0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17080_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD1LD_0RE0RA_---0LF_0RG0LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
