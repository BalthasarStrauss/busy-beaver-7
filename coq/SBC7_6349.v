(* SBC7_6349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_00 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_01 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6349_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_03 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_04 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RE0RE_1RA1RC_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6349_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RG0RE_1RA1RB_0RD1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_06 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RG0RE_1RA1RB_0RD1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6349_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LB0RE_1RA1RC_0RD0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6349_08 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LB0RE_1RA1RC_0RD0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_09 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_10 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6349_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
