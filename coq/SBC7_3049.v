(* SBC7_3049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_3049_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RD_1LG0LE_0RF---_0RB0RD_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_3049_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA1RE_1LB1LC_1RF0LF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3049_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD---_0RE1LA_1RA0RF_1LG1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3049_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD---_1RE1LD_0RB1LA_0RG0LD_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=011111 d1a=- *)
Lemma sbc7_3049_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_0LE0RC_1LB1LA_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3049_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_1LE1RE_1LA---_0RB0LG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3049_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_1LE1RE_1LA---_0RB0LG_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3049_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_1LE1RE_1LA---_0RB0LG_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_3049_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_1LE1RE_1LA---_0RB0LG_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=101111 d1a=1 *)
Lemma sbc7_3049_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD0RG_1RC0LE_1LB1LA_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3049_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1LC_1RA1LE_1RB0LA_1RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3049_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1LC_1RE1LE_1RB0LA_1RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3049_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD0RB_1LE0RA_0LB0RC_0LG---_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_3049_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD0RG_1LC0LE_0RF0RB_0LG---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_3049_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD0RG_1LC0LE_0RF1RB_0LG---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
