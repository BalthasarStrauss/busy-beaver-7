(* SBC7_5971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111101 d1a=1111 *)
Lemma sbc7_5971_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LD_1LE1LE_0LF0RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1111 *)
Lemma sbc7_5971_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LD_1LE1LG_0LF---_1RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5971_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_---0RA_1RG0LB_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5971_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_---0RA_1RG0LD_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5971_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_---0RA_1RG1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5971_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_---0RA_1RG1RA_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5971_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB0RF_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5971_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5971_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB0RF_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5971_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB0RF_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5971_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB1LA_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5971_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB1LA_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5971_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB1LA_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5971_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB1LA_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5971_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB1LA_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
