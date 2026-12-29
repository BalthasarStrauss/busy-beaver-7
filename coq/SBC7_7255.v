(* SBC7_7255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_00 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7255_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_0RG0RF_1RC---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7255_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LA1LA_0RB1RE_1LA0RF_1RC0RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7255_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD0RB_1RE0LA_1LA1RF_0RG---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7255_06 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD0RD_0RE0RG_1LB1RF_1RB0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7255_07 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD1LD_1RE0LA_1LA1RF_0RG---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7255_08 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LF0RD_0RE---_1LB1RG_0RE1LF_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7255_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RF0LA_1RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_10 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RF0LD_1RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_11 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RF0RF_1RC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_12 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_0LE---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_13 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1LB---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_7255_14 : ~halts (TM_from_str "1RB1LB_0LC1RD_1RB1LA_0RB1RE_0RG0RF_1LB---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.
