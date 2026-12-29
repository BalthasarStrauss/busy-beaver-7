(* SBC7_7250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7250_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7250_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_06 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7250_07 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7250_08 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LG---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_1LF0RF_1LB1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_7250_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE0LC_1LB1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE0LC_1LB1RF_1RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE0LC_1LC1RF_1RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE0LC_1RC1RF_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7250_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RE0LC_1RC1RF_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
