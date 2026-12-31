(* SBC7_18119.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18119) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_00 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1RC1RE_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18119_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LB1RA_0LG1RE_1LF1RB_1RB0LD_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1LE_0RF0LF_1LD0LC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG1LE_0RF0LF_1LD0LF_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RC0LE_1LF1RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_05 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_0LE1LE_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18119_06 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_0RG1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_07 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_1LF1RE_1LF---_0LG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18119_08 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LC_1LE1RA_0LF0RB_0RC1LG_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18119_09 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RC_0RE0RB_1LF1RA_1LG0LE_1LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat G D C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18119_10 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RE_0LE1LG_1LF1RA_1RC1RD_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18119_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RA0LE_0LD1RC_1LF1RG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18119_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RA0LE_0LD1RC_1RG1RG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18119_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1LF_1RA0LE_0LD1RC_1LF1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18119_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LD0LE_1LF1RD_0LG1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
