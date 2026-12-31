(* SBC7_20085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_20085_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_04 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_05 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_06 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_07 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD0RB_0LE0LB_0RA1RE_1RG---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20085_08 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LC_1RE0LC_---0RA_0RG1RD_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_09 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_10 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_11 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20085_12 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1LD_0LE0LB_0RA1RE_1RG---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20085_13 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_1RF0LE_1LB---_0LG0RA_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20085_14 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_1RF0LE_1LB---_0LG0RA_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
