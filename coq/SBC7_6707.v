(* SBC7_6707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC0LD_0RE1LF_1LC0RA_1RE1LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_6707_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RC1RB_1LE0RA_0LF1LE_0LC0LE_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6707_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LB_0RE0RE_1RF1LG_1LD0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6707_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LB_1RE1LD_0RA1RF_0LB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6707_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0LD_1LE1RA_0LF1LE_1RC0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_6707_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0LB0LD_1RF1RC_0RE0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6707_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0RE0RF_0LB0RA_0RG---_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0RE1RF_0LB0RA_1LE---_0LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6707_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0RD_0RE1LE_0LF0RA_1LC0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6707_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE1LD_1LC0LB_---0RF_1RD1RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_6707_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1RF_1LD0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6707_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA0LE_1LC1RF_1LD0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
