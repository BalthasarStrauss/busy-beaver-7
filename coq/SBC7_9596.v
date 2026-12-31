(* SBC7_9596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_9596_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RA_1LA0RG_1RC0LF_1LA0LD_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_9596_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RA_1LA0RG_1RC0LF_1LA0LD_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_0RD0RD_1LG---_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_0RD0RD_1LG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_0RD1LE_1LG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_1LG0RD_1LD---_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LF_1RF1RF_0RB0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9596_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LA1LA_0RE0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9596_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LA1LA_0RE0LD_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9596_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RF_1LA1LA_1RE0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9596_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0RE0LD_0LF0LD_1LA---_1RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9596_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_0RE1LC_1LF1RF_0LA0LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9596_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LB_0RE0RG_1RF1RF_1LA0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LD_0RE0RG_0LF0RA_1LA0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9596_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1LD_0RE0RG_0LF0RA_1LA0LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
