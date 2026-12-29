(* SBC7_7257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7257_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7257_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7257_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1RC---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_06 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_1LA0RF_1RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7257_07 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_1LD0RF_1RC0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_08 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_1LD0RF_1RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7257_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LD_1RE0LA_1LA1RF_0RG---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RE1LA_0RB1RF_0LC0RB_0RE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RE1LA_0RB1RF_0LC0RB_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7257_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RE1LA_0RB1RF_0LC0RB_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7257_13 : ~halts (TM_from_str "1RB1LB_0LC1RE_---1LD_1RA0LC_1RF1LE_1RD1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7257_14 : ~halts (TM_from_str "1RB1LB_0LC1RE_---1LD_1RA0LC_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
