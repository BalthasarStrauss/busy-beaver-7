(* SBC7_1709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1709_00 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_1709_01 : ~halts (TM_from_str "1RB0LB_1RC1RD_1LD1RG_0RG0LE_---0LF_1LG1LD_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1709_02 : ~halts (TM_from_str "1RB0LB_1RC1RD_1RD1RF_0LE---_0LA1LE_1RG0RG_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1709_03 : ~halts (TM_from_str "1RB0LB_1RC1RE_0LD---_1RG1LA_0LF0RG_1RG1LF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1709_04 : ~halts (TM_from_str "1RB0LB_1RC1RE_0LD1RA_1LB0LE_0RG0RF_1LC---_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1709_05 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD---_1LE1RF_0LF1RA_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_1709_06 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0RB_0LE1RA_1LF---_0RG0LG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_1709_07 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0RB_0LE1RA_1LF---_0RG0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_1709_08 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0RB_0LE1RG_1LF0LA_0RE0LE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_1709_09 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LC_0LF0RE_0RF1RD_1RA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1709_10 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1LA_0RG0LA_0RF---_0LG1RD_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1709_11 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD1LE_0RG0LA_1LF0RF_---1RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1709_12 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RB_0LA1RA_1LF---_0RG0LG_1LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_1709_13 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RB_0LA1RA_1LF0LG_---0LE_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1709_14 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RB_0LA1RA_1LF0RG_0RE0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.
