(* SBC7_5702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5702_00 : ~halts (TM_from_str "1RB0RD_1RC1RB_1RD0LE_0LC1RF_0LB1LE_1RG0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5702_01 : ~halts (TM_from_str "1RB0RD_1RC1RB_1RD0LE_0LE1RF_0LB1LE_0RG0RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5702_02 : ~halts (TM_from_str "1RB0RD_1RC1RB_1RD0LF_1RE1RG_0LC---_0LB1LF_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5702_03 : ~halts (TM_from_str "1RB0RD_1RC1RB_1RD0LG_1RE1RF_0LD---_0LC0RA_0LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat G D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5702_04 : ~halts (TM_from_str "1RB0RD_1RC1RC_0LA---_0RE1LF_1LF1RG_0LG0RB_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5702_05 : ~halts (TM_from_str "1RB0RD_1RC1RC_0LA0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5702_06 : ~halts (TM_from_str "1RB0RD_1RC1RC_0LA1RC_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5702_07 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA1RC_---0RE_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5702_08 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LC0LD_1RD1LE_0LB1RF_0RG0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_5702_09 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0RF_0LE0LD_1RF0LC_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5702_10 : ~halts (TM_from_str "1RB0RD_1RC1RC_1RD0RA_0LE0LF_---1LD_1RA1LG_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5702_11 : ~halts (TM_from_str "1RB0RD_1RC1RC_1RD0RA_1RE0LF_0LD---_1RA1LG_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5702_12 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB---_1RE0LE_1LF1RF_0RA0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5702_13 : ~halts (TM_from_str "1RB0RD_1RC1RD_0LB---_1RE0LE_1LF1RF_0RA0LG_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5702_14 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA---_1RE0LE_1LF1RF_0RA0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
