(* SBC7_2864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2864_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_1LA1RG_1LA---_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_1LA1RG_1LA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_1LA1RG_1LG---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2864_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LG_0RF0RG_---1LC_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2864_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LG_0RF0RG_---1LG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1RD_0RF0RG_---1LG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2864_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1RE1RG_1LF1RA_---1LG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0LE1RD_0RF0LE_1LG0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2864_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0RE1LD_0LF0RA_1LG1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2864_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0RE1LG_1LF---_1RA0RC_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2864_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0RE1LG_1LF---_1RA0RC_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0RE1LG_1LF---_1RA0RG_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2864_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_0RE1LG_1LF---_1RA0RG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2864_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE0LC_1LA0LA_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2864_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE0LC_1LA0LA_0RG0RC_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
