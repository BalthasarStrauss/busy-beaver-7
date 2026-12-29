(* SBC7_2440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2440_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RE_1RF0RE_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2440_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RE_1RF0RG_0RA0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2440_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LC---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2440_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LC---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2440_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LD---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2440_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LD---_1RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2440_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LF---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2440_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LF---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_2440_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LD---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_2440_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LD---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2440_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LF---_0LB0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2440_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LF---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_2440_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RF---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_2440_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RF---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_2440_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RG_0RF---_1RD1RF_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.
