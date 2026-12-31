(* SBC7_16906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16906_00 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD0RE_1RF1LC_---0LB_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16906_01 : ~halts (TM_from_str "1RB1RD_1RC1RC_0LD1RE_1RF1LC_---0LB_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16906_02 : ~halts (TM_from_str "1RB1RD_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16906_03 : ~halts (TM_from_str "1RB1RD_1RC1RD_0RD0RA_0RE0LD_1LF0RG_1LB---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16906_04 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_0RG0LE_0RA1LF_0LG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16906_05 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_0RG0LE_1RF1LF_0LG1LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16906_06 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1RA1LF_1LD0LG_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_16906_07 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0LG_1RF0LE_1LD1LF_0LC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_16906_08 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD0RG_1RF0LE_0RE1LF_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16906_09 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_0RF0LC_0LF0LG_0LB0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16906_10 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_0RF0LC_0LF1LG_0LB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16906_11 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_0RG0LC_0LF0RA_0LB---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16906_12 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_0RG0LC_0LF0RB_0LB---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16906_13 : ~halts (TM_from_str "1RB1RD_1RC1RE_1RD0RG_1LE1RE_0RC0LF_1LB0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16906_14 : ~halts (TM_from_str "1RB1RD_1RC1RE_1RD1RG_0LE0RC_0LA0RF_1LD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
