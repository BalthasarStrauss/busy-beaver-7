(* SBC7_4773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4773_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA0LF_1LB1RD_0RE1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4773_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1LB1RD_1LC1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4773_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1LF1RD_1LC1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4773_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LG0LD_1RA1LF_1RD1RD_1LC1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4773_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LE0RG_1RD0RF_1LB0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4773_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LE0RG_1RD0RF_1LB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4773_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LE1RG_1RD0RF_1LB0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4773_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LE1RG_1RD0RF_1LB0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4773_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LE1RG_1RD0RF_1LB0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4773_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LE_1LF0RG_1LG---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4773_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_0RA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4773_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_0RA1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4773_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_1LG0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4773_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_1LG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4773_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LF_0LA0RF_1RE1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.
