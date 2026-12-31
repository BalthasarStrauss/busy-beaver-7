(* SBC7_16931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16931_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LD---_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16931_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LF---_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16931_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LF---_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16931_03 : ~halts (TM_from_str "1RB1RE_0LC0RG_---1LD_0LE0LF_1RF0LF_0RA1LB_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16931_04 : ~halts (TM_from_str "1RB1RE_0LC0RG_---1LD_0LE1RB_1RF0LF_0RA1LB_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16931_05 : ~halts (TM_from_str "1RB1RE_0LC0RG_---1LD_0LE1RB_1RF0LF_0RA1LB_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16931_06 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LD1LC_1RD1RE_0RF1RF_1RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16931_07 : ~halts (TM_from_str "1RB1RE_0LC0RG_0LG1LD_1LE---_1RF0LC_1LE0RA_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16931_08 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RA1RD_1LA0LB_0LG1LF_---0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16931_09 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RA1RD_1LE0LB_1RB1RF_---1LG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16931_10 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RD1RC_1LE1RA_0LF---_1RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16931_11 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RD1RC_1LE1RA_0LF---_1RC0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16931_12 : ~halts (TM_from_str "1RB1RE_0LC0RG_0RE1RD_1LE0LB_1RB1RF_---1LG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16931_13 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LA1LD_1RA1LE_0RF1LF_0RB0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16931_14 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1RC_1RA1LB_0RF---_0LD1RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
