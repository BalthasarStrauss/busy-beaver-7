(* SBC7_2653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2653_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LA0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2653_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2653_03 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LD0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2653_04 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LD0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_05 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RB0LB_0RF1RG_0LD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_2653_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RD1LC_0RF0RC_---0RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2653_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LF---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2653_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RD0LE_0LB0RF_0RG0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_2653_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RD0LE_0LB0RF_1RG0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
