(* SBC7_16885.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16885) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16885_00 : ~halts (TM_from_str "1RB1RD_1RC0LB_0LD---_0RE1LE_1RA0LF_1LG0RD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_01 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD1LA_0LE1RF_1LB0LF_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16885_02 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD1LA_0LE1RF_1LB0LG_1RE---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_03 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD1LA_0LE1RF_1LB1LF_1RE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16885_04 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0RA_1LF1LE_---1RA_1RE1LG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16885_05 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0RA_1LF1LE_---1RA_1RE1LG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_06 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_07 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_08 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_10 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_0RA1RF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_11 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB0RG_1LD0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16885_12 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16885_13 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LE_1LE1RF_0LB1RG_1LE---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16885_14 : ~halts (TM_from_str "1RB1RD_1RC0LC_0RD0LF_1LE0RG_0LB0LC_0LD---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.
