(* SBC7_2862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2862_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LC_1LA0RF_1LA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LC_1LA1RF_0LC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2862_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LC_1LA1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2862_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LF_1LA0RG_0RD---_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2862_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LF_1LA1RG_0RD---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2862_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE0LF_1LA1RG_0RG---_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LE_0RF0RG_---1LG_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2862_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LE_1LA0RF_1LA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2862_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LE_1LA0RF_1LA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2862_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LE_1LA1RF_0LC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2862_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LE_1LA1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_0RD0RF_1LA0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_0RD0RF_1LA0LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_0RD0RF_1LA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2862_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RE_1LE1LF_0RD0RF_1LA0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
