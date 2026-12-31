(* SBC7_11974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_11974_00 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RB_0LE0LG_1RG1RF_0RG---_1LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11974_01 : ~halts (TM_from_str "1RB1RF_0RC1RA_0RD0RB_1RE1LG_0LA0LA_0LD---_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11974_02 : ~halts (TM_from_str "1RB1RF_0RC1RA_0RD0RB_1RE1LG_0LA0LD_0LD---_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11974_03 : ~halts (TM_from_str "1RB1RF_0RC1RA_0RD0RB_1RE1LG_0LA0LG_0LD---_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=100110 d1a=11 *)
Lemma sbc7_11974_04 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1LD_0LE0RB_1LA1LC_0RG0RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11974_05 : ~halts (TM_from_str "1RB1RF_0RC1RB_0LD0RA_0RE0LD_1LF0LC_0LG---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11974_06 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD0RA_1RE1LF_1LA1RG_1LD1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11974_07 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD0RA_1RE1LG_1LA0RF_---0LD_1LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11974_08 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD0RA_1RE1LG_1LA1RF_---0LD_1LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11974_09 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE---_0RA1LF_0RG0LF_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11974_10 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE---_0RA1LF_0RG0LF_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11974_11 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE---_0RA1LF_0RG0LF_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11974_12 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE0LC_0RA1LE_0LD0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11974_13 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE0LG_1RC0LF_0LB0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11974_14 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE0RE_0RA0LF_0LB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
