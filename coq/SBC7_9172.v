(* SBC7_9172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9172_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB0RD_1RE1RA_1LF1RG_0LA1LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9172_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB0RD_1RE1RA_1LF1RG_0LA1LE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LD_1LA0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LD_1LA1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LD_1LA1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_05 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LE_1LA1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LE_1LA1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LF_1LA0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LF_1LA1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9172_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB1RD_0RE0RG_0LF0LF_1LA1RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9172_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_0LF0RA_0LA---_0LC1RG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9172_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_0RF0RA_0LA---_0LC0RG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9172_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_0RF0RA_0LA---_0LC0RG_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9172_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_0RF0RA_0LA---_1LG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_9172_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LC1RD_1LF0RA_0LA---_0LC1RG_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.
