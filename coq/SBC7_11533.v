(* SBC7_11533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11533_00 : ~halts (TM_from_str "1RB1RE_0LC1LA_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11533_01 : ~halts (TM_from_str "1RB1RE_0LC1LA_0LD1RD_0LE0RC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11533_02 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RA0LD_1LE1LC_0RB1RF_0RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11533_03 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0LE---_0RG1RF_0RA0LF_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11533_04 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA---_0RF0RG_1RC0RD_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11533_05 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA---_0RF1RG_1RC0RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11533_06 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA---_0RF1RG_1RC0RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11533_07 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA0LD_0RF0RG_1RC0RD_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11533_08 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA0LD_0RF1RG_1RC0RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11533_09 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LB_0RA0LG_0RF1RD_1RC0RD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11533_10 : ~halts (TM_from_str "1RB1RE_0LC1LA_1RD1LC_1RG0LE_0RG0RF_0LB0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11533_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_0LB0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11533_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_0LC0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_11533_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11533_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_0LE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.
