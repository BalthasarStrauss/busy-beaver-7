(* SBC7_5539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5539_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE0RG_1LB1RF_0RB1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5539_01 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LB_1LB1RF_0RB1RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5539_02 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5539_03 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LF_1LB1RC_0RC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5539_04 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5539_05 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD0LD_1RA1RE_1LF0LC_0RE0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5539_06 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_5539_07 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB0LE_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5539_08 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB0RB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_5539_09 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB0RB_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5539_10 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB1RA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_5539_11 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB1RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_5539_12 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_0RB1RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5539_13 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_1LE0RB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5539_14 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RD1LB_0RE---_1LB1RF_1LE0RB_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.
