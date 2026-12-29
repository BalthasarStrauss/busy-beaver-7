(* SBC7_6710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_6710_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1LA1LD_1RF0LB_0RB1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6710_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1LA1RF_1RD0RE_0RC0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1LB1RD_0RE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1LB1RD_0RE1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6710_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1LB1RD_0RE1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LB_1LC1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LF_1LC1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RC_1LC1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RD_1LC0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RD_1LC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RD_1LC1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA1LF_1LB1RD_1LC1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA1LF_1LF1RD_1LC1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_6710_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA1LF_1RC1RD_1LC1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6710_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA1LF_1RD0LB_0RE1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
