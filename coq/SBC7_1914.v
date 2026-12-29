(* SBC7_1914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1914_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1RF_---1LG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1914_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1RF_0RA1LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1914_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RD_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1914_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RD_1RA0RF_1LG0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1914_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RG_1RA0RF_1LA0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA1RG_1RA0RF_0RC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA1RG_1RA0RF_0RC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA1RG_1RA0RF_1LA0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1914_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RB_1RA0RD_0LG---_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_1914_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RD_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RD_1RA0RG_1LA---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_1914_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RF_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RF_1RA0RG_1LA---_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_1914_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RG_1RA0RG_1LA---_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.
