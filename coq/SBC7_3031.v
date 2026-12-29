(* SBC7_3031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3031_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RF_1LA0LE_1RF0LB_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3031_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA0RF_1LA0LE_1RF0LB_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3031_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1LD_1RE0LC_1RF1RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3031_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_1LE0RE_0LC1RF_---1RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3031_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RC_1RF0RE_0LC0RG_1LG0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3031_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RE_0LE1LA_1LB1RF_1RG---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3031_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RE_1LC1LA_0RB1RF_0LA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RC1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RC1RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_0RC1RB_0RE1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RA1RB_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RA1RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RA1RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3031_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0LE1LA_1RA1RB_0RE1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3031_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_0RB0RE_1LF0RB_0LG---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
