(* SBC7_12101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12101_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE0RE_0RA0LB_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12101_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE0RE_0RA0LB_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12101_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE0RE_0RA0LB_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12101_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RE0RE_0RA0LB_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=01 qR=11 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12101_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_1RE0LC_0LF0RA_1LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [0;1] [1;1] [0;1] [1;1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12101_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0LD_1RB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12101_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0LD_1RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RF_1RB0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RF_1RB1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RF_1RB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RG_1RB0LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA0RG_1RB0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12101_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA1LA_1RB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12101_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1LC_0RA1RG_1RB1LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12101_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LA1RD_0RA0RF_1RB0LG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.
