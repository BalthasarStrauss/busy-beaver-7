(* SBC7_4793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4793_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1RG_1RC1LC_1LC1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4793_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1RG_1RC1LC_1LC1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4793_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1RG_1RC1RG_1LC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4793_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0RE0LD_0LB1RG_1LD---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4793_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0RE0LD_1LD0LB_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4793_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LB_0LB0RA_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4793_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LB_0LB0RA_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4793_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LB_0LB0RA_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4793_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LD_1RA0LD_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4793_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0LG_1LC---_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4793_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE0RF_1LC---_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4793_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1RB_1LC---_0LA0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4793_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1RB_1LC---_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4793_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1RB_1LC---_1LB0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4793_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_1LE1RB_1LC---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
