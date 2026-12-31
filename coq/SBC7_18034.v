(* SBC7_18034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18034_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_0RA0LF_0LG1RD_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18034_01 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RE_1RC---_0RA0LF_0LG1RF_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18034_02 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1RF_0LA0RB_0RC1RE_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18034_03 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1LC1RF_0LF0LB_0RG1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18034_04 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RB_1RE1RF_0LF0LB_0RG1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18034_05 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RE_0LA0RG_0RF1LD_1LD1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_18034_06 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LA---_0RF0LG_1LD1RA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18034_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_0LE0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18034_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD0LC_1LE---_1LA0LG_0RG0LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18034_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD1LE_1LB---_1LA0LG_0RG0LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18034_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_0RD1LE_1LE---_1LA0LG_0RG0LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18034_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0LG_1LA1RE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18034_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RF_1LA1RE_1RD0LG_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18034_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RF_1LA1RE_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18034_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RF_1LA1RE_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
