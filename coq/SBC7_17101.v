(* SBC7_17101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_00 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RF_1RF0RD_0RA1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_01 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RF_1RF0RD_0RA1LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_02 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RG_1RF0RD_0RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_03 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RG_1RF0RD_0RA1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_04 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB0RG_1RF0RD_0RA1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_05 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RA_1LB0RG_0RD1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17101_06 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0RF_1LA1RG_---1LF_0LG1LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_07 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1LB_1LB---_1RF0LC_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_08 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1LB_1LB0RG_1RF0LC_0RA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17101_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_0LD1LF_0LA0RE_1LD0LE_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17101_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0LG_1RE0LG_1LB0RF_1RD1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17101_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17101_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE1LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_17101_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE1RF_0LB1RC_1LG0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17101_14 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_1LB---_1LC0LD_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
