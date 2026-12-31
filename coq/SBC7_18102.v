(* SBC7_18102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_18102_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RD1LE_0LC1LF_0RG---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_18102_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_1LE0LD_1RB0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18102_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_1LF0LE_0RA1LA_0RE1RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18102_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LE_1LA0LE_0RA1LA_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18102_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LF1LA_0RB0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_18102_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RG_1LA0LE_1LC1LD_1RC1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_18102_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RG_1LE0RB_1LA0LA_---0RA_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18102_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RE_1LF0RE_1LC0RG_1LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18102_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LA0LE_0LF1RF_0RB1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18102_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LA0LE_0LF1RF_0RG1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18102_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_0LF0LE_0RA1LA_0RC---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18102_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_0LC1LE_0RC---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18102_12 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_1LA0LF_1LA1RG_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18102_13 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RF_1LA1RE_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18102_14 : ~halts (TM_from_str "1RB0LE_0LC---_1RG1RD_0LE0LG_0LF1LE_1RF1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
