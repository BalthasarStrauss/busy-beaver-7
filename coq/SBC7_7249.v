(* SBC7_7249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC0RF_1RG---_0LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1LF_1LB0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1LF_1LB1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1RF_0LF0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1RF_0LG---_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1RF_1LF0RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_06 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1RF_1LG---_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_07 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RC1RF_1LG---_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_08 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_0LE---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7249_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7249_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA0RB_0RB1RE_0RG0RF_1LB---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.
