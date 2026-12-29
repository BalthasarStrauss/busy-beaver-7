(* SBC7_6953.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6953) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_00 : ~halts (TM_from_str "1RB1LA_0LC1RE_---1LD_1RA0RG_1RF0RF_1RD1RE_0LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_01 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LA1LD_1RA0LG_1RF0RF_1RD1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_02 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LC1LD_1RA0LG_1RF0RF_1RD1RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6953_03 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LD0RB_0RE1LA_1RF0LC_1RG---_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6953_04 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LD0RB_0RE1LA_1RF0LC_1RG---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6953_05 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LD0RB_0RE1LA_1RF0LC_1RG---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_06 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RD1LD_1RA0LB_0RG0RF_1RC1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6953_07 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RF1LD_1RA0LG_1RD0RB_0LD1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6953_08 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RF1LD_1RA0LG_1RF0RB_1RD1LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6953_09 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RF1LD_1RA0LG_1RF0RB_1RD1RE_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6953_10 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RF1LD_1RA0LG_1RF0RB_1RD1RE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_11 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LC1LD_1RA0LG_1RD0RF_0LD1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_12 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LC1LD_1RA0LG_1RD0RF_0LD1RE_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6953_13 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LC1LD_1RA0LG_1RD1RF_1RB1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_6953_14 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LD0RB_0RA1LB_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
