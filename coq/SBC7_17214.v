(* SBC7_17214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17214_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RB_0LB0RF_0RG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17214_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LE1RB_0LB0RF_0RG---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17214_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LF_1LE0RG_0LB---_1LB1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17214_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0RF_1LE0LG_0LB0RF_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17214_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_0LF0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17214_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RA_1LF0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17214_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB0RF_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17214_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RB_0LB1LA_0RD0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17214_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LF_1LE1RB_0LB---_0LD0RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17214_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17214_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17214_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1RE_1RE---_0LF0LC_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17214_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RG_0RA0LE_1LB1LF_0RB---_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17214_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17214_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
