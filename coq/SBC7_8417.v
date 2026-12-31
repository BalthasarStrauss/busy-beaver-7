(* SBC7_8417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8417_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LE0LA_1RF1RG_1RC0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0010 d1a=1 *)
Lemma sbc7_8417_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RB_0RD0RG_1LC1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;0;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=1 *)
Lemma sbc7_8417_02 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RE_0LF0RB_1RD0RG_0LE1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8417_03 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_1RB---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8417_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_1RB---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8417_05 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_0LC1LA_0RG0RB_1RB---_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8417_06 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD0LG_0RE1LD_1RG0LF_1LA---_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8417_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LC_1RA0LA_0RG0RF_---0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8417_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LC_1RA0LA_1RG0RF_---0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_09 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1RA_0LE0LA_1RF1RG_0RA0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1RA_0LE0LA_1RF1RG_0RA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1RA_0LE0LA_1RF0RG_1LC0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1RA_0LE0LA_1RF0RG_1LC0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1RA_0LE0LA_1RF0RG_1LC0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_8417_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_0RD1RA_0LE0LA_1RF0RG_1LD0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
