(* SBC7_1706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1706_00 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1706_01 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1706_02 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RA_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1706_03 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD---_1LE1RG_0LB0RC_0LG1RA_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1706_04 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1LG_0RE0RC_1LF1RB_0LA1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1706_05 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1LG_0RE0RC_1LF1RB_0LA1RF_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1706_06 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD1LG_0RE0RC_1LF1RB_0LA1RF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1706_07 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RE_0LF0LA_0RF---_1RA0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1706_08 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RE_0RG0LA_0RF---_1RA0RD_0LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1706_09 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RE_1RC1LD_1RF0RC_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1706_10 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RE_1RC1LD_1RF0RC_1RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1706_11 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD1LC_1LE1RG_0RD0LF_---0LA_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1706_12 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD1LC_1LE1RG_1LD0LF_---0LA_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1706_13 : ~halts (TM_from_str "1RB0LB_1RC1LG_0LD---_0LE1LD_1RE1RF_0RA0RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1706_14 : ~halts (TM_from_str "1RB0LB_1RC1LG_0RD---_0RE0RC_1RF1RB_0LB0LB_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
