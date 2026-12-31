(* SBC7_17988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17988_00 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0LB_1RB0LF_1RA0LB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17988_01 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_0LE0RA_1RB0LF_1RA0LB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17988_02 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1RE0LE_0LF0LC_0LA1LD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17988_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_0LE0LD_1RA0LF_0RG0LG_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17988_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RB_1RE0RF_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17988_05 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LG_0RE0RG_0LA1RF_1RD1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17988_06 : ~halts (TM_from_str "1RB---_1LB1RC_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17988_07 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1LF0RE_1RF1RA_1RD0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17988_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1LG0RE_1RF1RA_1RD0RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17988_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0RD_0RF1LC_1RD0LG_0LB1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17988_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LD_0LB1RE_0RF0RA_1RG0RF_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17988_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LC_0RE1RA_0LF1RA_1LC0RD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17988_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0RD_0RG1LB_1RD1RF_1RC0RE_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17988_13 : ~halts (TM_from_str "1RB---_1LC0RB_0RE1LD_1RE0LD_1RG0LF_0RA0LE_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G C [0] [1] [0;0] [1] [0;1;1] [1;1;1] [0;0;0] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=110101 d1=101101 d1a=101 *)
Lemma sbc7_17988_14 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE0LG_1LA1RF_1LG0RA_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
