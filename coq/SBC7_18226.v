(* SBC7_18226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18226_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_18226_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_1LC0RA_0LF1LF_1RF0LG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;0;0] [1] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_02 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_0LE0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_03 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_0LF0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_0RC0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_05 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1LA0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_06 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1LB0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_07 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1LG0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18226_08 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1RA0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_09 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1RB0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18226_10 : ~halts (TM_from_str "1RB---_1RC1LB_1RD1LE_1LC0RG_0LB1RF_1RE0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18226_11 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RF_0LE0LC_1LB1RG_1RE1RA_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18226_12 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RA_0LA0RB_1LF1RF_0LC0RG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18226_13 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RE_1LB0LC_0RB0RG_0RD0RC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_18226_14 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LF_1LE1RB_0LA0LB_1LD0RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
