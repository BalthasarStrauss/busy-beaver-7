(* SBC7_18201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18201_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LG_1RF0LB_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18201_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1RA1LG_1RF1LG_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18201_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE1RB_0RA0RE_1RG0LB_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18201_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE1RB_0RA0RE_1RG0LC_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18201_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_0RF1LE_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18201_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF1LE_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18201_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1RC0RA_0RF1LE_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_18201_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0LB_0RB0RA_1RE1RC_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18201_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0RD_0RB0RA_1RC0LF_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18201_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE1LG_1RB0RA_1RE0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18201_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE1LG_1RB0RA_1RE0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18201_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RG0LB_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18201_12 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RG0LD_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18201_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_0LE1LC_1RF1RE_1RG0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18201_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_1RE0LB_0RA1LB_1RG1RF_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
