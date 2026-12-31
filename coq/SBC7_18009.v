(* SBC7_18009.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18009) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18009_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD0LC_1RE1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18009_01 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RE_1LB1RC_1LB0RG_0LG---_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18009_02 : ~halts (TM_from_str "1RB0LC_0RC0RB_0RD0RG_1LE1RF_1LF---_0RF0LA_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18009_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1RF_1RE0LB_1LA0LC_1RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18009_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LA1RF_1RE0LB_1LA1RG_1RG---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18009_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_0RD0LG_1LE1RA_1LF0RF_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18009_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LB0LD_1LA1RA_1LF0RF_1RE1RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18009_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LE_0RC0RE_1LA0RA_1RG---_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18009_08 : ~halts (TM_from_str "1RB0LC_0RC1LB_1LD1LE_1LA0RG_1RF---_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18009_09 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LD---_1LA0RG_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_18009_10 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LG_0RE1LF_1RA1RC_0LA---_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18009_11 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE---_1LB1LF_0RA1LG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18009_12 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1RC_1RE1RF_0LC0RD_0RG0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_18009_13 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LD0RA_0LE1RG_1RF1LE_1RC1LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [1] [1] [1] [1;1;0;1] [1;1;1;1] [1;1;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18009_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD0LF_1RE0RG_1LA0LE_1RA0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.
