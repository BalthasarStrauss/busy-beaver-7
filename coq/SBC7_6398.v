(* SBC7_6398.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6398) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6398_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD0RA_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD0RE_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD0RE_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD1LF_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD1LF_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6398_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA---_0RD1LG_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA0RA_0RD---_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA0RA_0RD---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA1RB_0RD1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6398_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA1RC_0RD---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1LG0RE_1RA1RG_0RD1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1RA0RE_0LF1RB_0RD1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1RA0RE_1RA1RB_0RD1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1RA0RE_1RA1RB_0RD1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6398_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_1RE0RE_1RA1RB_0RD1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
