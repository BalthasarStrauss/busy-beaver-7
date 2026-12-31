(* SBC7_18208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB0RA_0RG0LD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18208_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB0RA_0RG1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB0RE_0RG0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB0RE_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB0RE_0RG1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_1RB1LF_0RG1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18208_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1RE1LG_1RB0RA_1RE0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18208_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1RE1LG_1RB0RA_1RE0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18208_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1RE1LG_1RB0RA_1RE0LB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18208_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1RE1LG_1RB0RA_1RE1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18208_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1LD_0LF0LB_1RG1LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18208_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1RE0LB_1LB1RB_0RG0LB_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18208_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RD_1RA0LE_0LF0LF_0RB1RF_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18208_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RD_1RA0LE_0LF1RB_0RB1RF_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18208_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RD_1RA0LE_0LF0LF_0RB1RF_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
