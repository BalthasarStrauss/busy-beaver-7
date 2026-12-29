(* SBC7_2357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LF_1RE0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1LB1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE---_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE---_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE---_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2357_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE---_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2357_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE---_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2357_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE0RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2357_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1LG_1RE0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2357_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1RE_1RE0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2357_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1RE_1RE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2357_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1RG_1RE0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_2357_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA0RF_1RD1RG_1RE1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2357_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RB_1RF1RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2357_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1RB_1RF1RE_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
