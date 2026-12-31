(* SBC7_8369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8369_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_0RF1LG_1LC---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8369_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1LD1RF_0LG---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8369_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LE_1RG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8369_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LE_1RG1RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8369_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LG_0LA---_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8369_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LG_1RF1LE_0LA1RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_8369_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LG_1RF1LE_0LA1RB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8369_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RE_1LA0LD_---0RF_1RA0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8369_08 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RE_1LA0LD_---0RF_1RC0RG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8369_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RE_1LA0LD_---0RF_1RC0RG_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8369_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RE_1LA0LD_---0RF_1RG0RB_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8369_11 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RG_1RE0LD_1RF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_8369_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0LA_1RF0LE_1LB1LG_0RA0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_8369_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA0LA_1RF0LE_1LB1LG_0RA0RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8369_14 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1RE_0LF0RC_0RD0RF_1LC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
