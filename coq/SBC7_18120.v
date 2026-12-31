(* SBC7_18120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18120_00 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LC_0LC0RE_0LF1LD_0RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18120_01 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LC_0LC0RE_1RB1LD_0RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18120_02 : ~halts (TM_from_str "1RB---_1RC0RF_1RD1LC_0LC1RE_0LG1LF_0RG0LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18120_03 : ~halts (TM_from_str "1RB---_1RC0RG_0LD1RF_1RE1LD_1RB1LC_1RA0RE_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18120_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF1LE_0RE0LC_0RB0RA_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18120_13 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1LE_1RE0LE_1LB1RF_0RG0RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18120_14 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RA_1LE1RG_0LB1LF_0LD0RC_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
