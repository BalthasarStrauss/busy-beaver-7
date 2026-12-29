(* SBC7_1750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LA0RF_1RD0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LA0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LA0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LA0RF_1RD1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_04 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_05 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LC0RF_1RD0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1750_06 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LC0RF_1RD0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_07 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LC0RF_1RD1RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_08 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1LG_1LF0RF_1RD0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1750_09 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LC_1RE1RB_1RF0RG_1LA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1750_10 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LD_1RE1RF_1LB1RG_1LA---_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1750_11 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LD_1RE1RG_1LF1RF_0RB0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=101010 d1a=1 *)
Lemma sbc7_1750_12 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_0RE0RA_0RF0LG_1LG1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=101010 d1a=1 *)
Lemma sbc7_1750_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_0RE1RA_1RF0LG_0RA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_1750_14 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LE_1RE0RG_1LA0RF_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.
