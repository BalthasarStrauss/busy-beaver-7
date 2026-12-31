(* SBC7_17994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17994_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1RE_1LD1LF_0RD0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17994_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RC1RE_0LG1LF_1RD0LE_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17994_02 : ~halts (TM_from_str "1RB---_1RC0RE_0LD1RG_1LE1RD_0LG0LF_1LE1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17994_03 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RF_1LE0LD_0LF0LG_0RA0LF_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17994_04 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RF_1LE0LD_0LF0LG_0RA0LF_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17994_05 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RE_1LG1LE_0RG0LF_0LD0RA_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17994_06 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0LE1RD_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17994_07 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0RE1LD_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17994_08 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_1LE0LD_1LB0LE_0RG0LB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17994_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LF_1RA0LE_0LD1RC_1RG1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17994_10 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LE_0LC0RA_1LC1RE_1RG0RG_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17994_11 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RF_1LE1RD_0LF0LD_0RB0RA_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17994_12 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0LF_1RE0LF_1LC0RA_1LD1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_17994_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LB_1RE0LD_0RF1LG_0LC1RA_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17994_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1LF_0LE0RA_0RA1LC_0RG1LF_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
