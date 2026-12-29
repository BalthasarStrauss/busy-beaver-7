(* SBC7_2356.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2356) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2356_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD---_1RG0RG_1RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2356_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD---_1RG1LA_0LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2356_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD---_1RG1LA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2356_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD---_1RG1LA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2356_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0LF_1RE0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2356_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0LG_1RE---_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2356_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0LG_1RE1LA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2356_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0RB_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2356_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0RE_1RG---_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2356_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0RE_1RG---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2356_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0RG_1RE1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2356_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD0RG_1RG---_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2356_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LB_1RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2356_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LD_1RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2356_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LD_1RE1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
