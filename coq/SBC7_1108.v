(* SBC7_1108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1108_00 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_0RE0LB_1LB1RC_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=11 *)
Lemma sbc7_1108_01 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_1RE0RC_1LA1RF_0RG0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=11 *)
Lemma sbc7_1108_02 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_1RE0RG_1LA1RF_0RC0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100111 d1a=1 *)
Lemma sbc7_1108_03 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_1RE0RG_1LA1RF_0RG0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1108_04 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1108_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE---_1LA0RG_1RE---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1108_06 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE---_1LA0RG_1RE---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1108_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RB_1LA1RG_1RE---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1108_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RB_1LA1RG_1RE---_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1108_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RG_1LA1RE_1RD---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1108_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RG_1LA1RE_1RD---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1108_11 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE0RG_1LA1RG_1RE---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1108_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF1LD_0LE0RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1108_13 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF1LD_0LE0RA_0RB1RB_0RG---_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1108_14 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF1RD_0LE0RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
