(* SBC7_18050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18050_00 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LG_1RE1RA_0LF1RB_1RG0RE_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18050_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE0LF_1RC0LC_0LC1RA_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18050_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RE_0LE0RD_1RG0LF_1LD0LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G B [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18050_03 : ~halts (TM_from_str "1RB---_0RC1LB_1LB0LD_0LE0RE_1RF1RC_1RF1RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18050_04 : ~halts (TM_from_str "1RB---_0RC1LB_1RD0RG_1RE0LE_0LF0LC_0LA1LD_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18050_05 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_0LE1RA_1LD0LF_1RB0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18050_06 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RE_1LE0RF_0LF0RG_0LG0LD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18050_07 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0LA_1RE0LF_1LD0LG_0LE0RB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18050_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE1RE_1RB0LF_1RA0RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18050_09 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0RG_1RE0RF_0LF0LG_1LA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18050_10 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RG_0LE0LE_0LF1LE_1RA1RC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18050_11 : ~halts (TM_from_str "1RB---_0RC1RG_1LC0LD_1LE0RG_1RF0LC_1RD0RA_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18050_12 : ~halts (TM_from_str "1RB---_1LB1RC_1LF1RD_0RE0RF_0LC0RA_1RE0LG_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18050_13 : ~halts (TM_from_str "1RB---_1LC0LC_1RF1LD_1RE0LG_1LA0RC_1RG0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18050_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LC_0RE0RG_0LF1RA_1LG0RD_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
