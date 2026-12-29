(* SBC7_5970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5970_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RC0LD_1LE1LC_1RA1LA_1RG0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101011 d1a=10101 *)
Lemma sbc7_5970_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RC0LD_1LE1LC_1RA1LA_1RG1LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1;0;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5970_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_0RF1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5970_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_0RF1RA_1RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5970_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_0RF1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5970_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RC1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5970_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RC1RA_1RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5970_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RC1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5970_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RF1RA_1RB1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5970_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_0LE0RF_0RB1LC_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5970_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_0LE0RF_0RB1LC_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5970_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_1LA0RF_0RB0LB_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5970_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_1LA0RF_0RB0LB_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5970_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_1LA0RF_0RD0LB_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5970_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_1LA0RF_0RD0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
