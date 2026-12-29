(* SBC7_2455.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2455) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2455_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2455_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2455_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2455_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_0RG1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2455_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_0LE0RF_1LA1RE_1RG0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2455_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LD_1LE0RF_0RF0LC_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_2455_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0RF_0LE---_1LF0RF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2455_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1LE---_0LA1RE_1LG0RB_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2455_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1LE---_0LA1RE_1LG0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2455_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LA0LC_1LG0RB_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2455_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LA0LC_1LG0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2455_11 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LA1RE_1LG0RB_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2455_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LA1RE_1LG0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2455_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LE0LC_1LG0RB_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2455_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LA_1RE---_0LE0LC_1LG0RB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
