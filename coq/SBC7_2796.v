(* SBC7_2796.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2796) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF0RC_0RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF0RC_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF0RF_0LG1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF0RF_0RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF1LA_0LF1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF1LA_0LG1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF1LA_0RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_1LB0RF_0LF1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_2796_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_1LB0RF_0RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_2796_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LD_0LE0LC_1RF0LA_0RG---_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_2796_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LD_0LE0LC_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2796_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LD_1RC0LB_0RD0RF_1LG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2796_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LD_1RC0LB_0RD0RF_1RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2796_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LD_1RC0LB_0RD0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2796_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LD_1RC0LB_0RD0RF_1RG---_0LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
