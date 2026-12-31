(* SBC7_18192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18192_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RE1LG_1RF0RA_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18192_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RE1LG_1RF0RA_1LC0RD_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18192_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0LD_1RF1RB_0RA0RF_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18192_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1RE0LD_0LF0RA_1LG1LD_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18192_04 : ~halts (TM_from_str "1RB---_1LC0RD_0LB0LD_1RE0LF_1RB0RA_0LG0RB_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18192_05 : ~halts (TM_from_str "1RB---_1LC0RD_0LB0LD_1RE0LF_1RB0RA_0LG0RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18192_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE0LF_1RB0RA_0LG0RB_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18192_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE0LF_1RB0RA_0LG0RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_18192_08 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE0LF_1RB0RA_0LG0RB_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18192_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE1LF_1RB0RA_0RG0LB_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18192_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE1LF_1RB0RA_0RG1LF_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18192_11 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE1RC_0RB0RA_0RD1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18192_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_1RE1RC_0RB0RA_1RF1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18192_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0RB_1RE0LB_0RB0LG_0RD1LF_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18192_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0RB_1RE0LB_0RB1RA_0RG1LF_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
