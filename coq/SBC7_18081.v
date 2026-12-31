(* SBC7_18081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18081_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA1RA_1LF0RG_1RE1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18081_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_0LD---_1LE0RF_0LG1LF_0RA1LG_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18081_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LE_0RC0RE_1LA0RA_1RG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18081_03 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_1RE0RB_0LF0LF_1RD1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18081_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_1RD0LB_1LE1RA_0LA0LF_0RD---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18081_05 : ~halts (TM_from_str "1RB0LC_0RC1LG_1RD0LB_1RE1RA_0LF---_0LA1LF_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18081_06 : ~halts (TM_from_str "1RB0LC_0RC1RC_0LD---_1LE0RG_0LF0LC_1RF0RD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18081_07 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RF_0LE0RA_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18081_08 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_1LE0LE_1RA1RF_1LC0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18081_09 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0RG_1LE1RC_1RF0LF_0RG1RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18081_10 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LD_1LE0LC_1RF0RC_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18081_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_0LE1RG_0LF1LE_1RC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18081_12 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LF_1LE0RG_1RA0LE_1RD1RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18081_13 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LC_0RE1LA_0LB1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18081_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD0LF_1LB1RE_1RG0RB_0RA0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.
