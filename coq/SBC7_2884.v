(* SBC7_2884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2884_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2884_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RE0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2884_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LG1LE_0LF0LC_0RC---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_2884_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LG1LE_1LF0LC_0RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2884_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LC_0RF1RG_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LC_1RF0RG_1RC1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2884_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LC_1RF1RG_0LE1LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_0RF---_1LG0RB_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2884_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_0RF1RG_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_0RF1RG_0LA0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1LF---_0RF1RG_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1RF---_0LG1LB_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1RF---_1RA0LG_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1RF---_1RA1LG_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2884_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LD_1RF---_1RA1LG_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
