(* SBC7_6032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0LF0LF_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0LF1RB_0RA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0LF1RB_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6032_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0RB0LF_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6032_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0RB1RB_0RA0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6032_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0RB1RB_0RA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_6032_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_0RB1RB_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB0LF_0RA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB0LF_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB1RB_0RA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6032_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB0LG_1RB1RB_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6032_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_0RB---_0RD0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6032_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RA_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6032_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RE_0RD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6032_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LB_1RB0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
