(* SBC7_17174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17174_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LA_0RE0RB_1RF1LC_1LF1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17174_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA0LG_0RE1RD_1LF0RA_1LC---_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17174_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1LF_1RE---_1LF1RG_1RB0LC_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17174_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD---_1RE1RG_1LA0RD_0RG1LF_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110010 d1=110110 d1a=11 *)
Lemma sbc7_17174_04 : ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RG_1LA0LB_0RF0LE_1LG1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17174_05 : ~halts (TM_from_str "1RB1RF_0RC1RF_0LD0RA_1LE---_0LG1RF_0RC0RD_1LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17174_06 : ~halts (TM_from_str "1RB1RF_0RC1RF_0LD0RA_1LE---_0LG1RF_0RC0RD_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17174_07 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD---_1RE1LE_0LG1LF_0RG0LD_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17174_08 : ~halts (TM_from_str "1RB1RF_0RC1RG_0LD0RB_1RE0LA_0RF0LF_1LC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17174_09 : ~halts (TM_from_str "1RB1RF_0RC1RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17174_10 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17174_11 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD---_1LE0RE_0RF0LE_0LG0RC_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17174_12 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LC_1RE1RD_1RA0LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17174_13 : ~halts (TM_from_str "1RB1RF_1LB0LC_0RA1LD_0LE---_1RC0LC_0RG1RD_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17174_14 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LA_0RE0LD_1LA1LF_0RG---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
