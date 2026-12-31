(* SBC7_12736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12736_00 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_0LE0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_12736_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_0LF0RF_1RB0RA_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12736_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1RD_0RC1LC_1RB1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12736_03 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RA_1LE0LG_1RE1RF_1LG0RC_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12736_04 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1RE_1LE1RF_1LB0RD_1RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12736_05 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_1LF1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12736_06 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE1RF_0LB0LE_0RG1RA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12736_07 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1LE1RF_0LB1LA_0RG1RB_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12736_08 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LE_1RE0RG_1RF0LG_1LE0RD_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12736_09 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LG_1RF1RA_1LD1RF_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12736_10 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LG_1RF1RA_1LD1RG_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12736_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LG0LE_0RA0LF_1LD1RE_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12736_12 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1RF0LE_1LD1RE_1RA0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=011110 d1a=- *)
Lemma sbc7_12736_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1RE0LD_0LF0RG_0LG1LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12736_14 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RG_0LE0LG_0LB0RF_1LE0RC_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
