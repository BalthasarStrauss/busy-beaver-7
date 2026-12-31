(* SBC7_17197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17197_00 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17197_01 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17197_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1RF_1RA0RA_1LC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17197_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1RF_1RA0RA_1LC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17197_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0RB0LE_1RB0LA_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17197_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0RB0LE_1RB0LA_0RG---_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17197_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB1LG_1RA1LE_0RC0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17197_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB1LG_1RA1LE_0RC0RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17197_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RF1LD_0LE1LG_0LC0RA_1LE1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LF1RD_0RE1RG_0RC0LA_1RE1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17197_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_0RB0LF_0RF0RB_0LG---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17197_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1RC0LF_0RF0RB_0LG---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17197_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE1LD_1LB0LC_1RD1RA_---0RE_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17197_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_1LE---_1RF1LF_0LC0RA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LG0RD_1RE---_1LF1RF_0RC0LA_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17197_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LB_1LE1RC_1RA---_1RG1RB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17197_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA0LD_1LE0LG_1LC1RB_---1RA_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
