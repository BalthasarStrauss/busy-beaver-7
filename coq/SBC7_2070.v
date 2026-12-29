(* SBC7_2070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2070_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA0RA_1RF0LB_1RC1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2070_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA0RA_1RF0LD_1RC1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2070_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA0RA_1RF1RG_1RC1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RD_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RD_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RF_1RF---_0RG0LD_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2070_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RF_1RF---_0RG0RA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RF_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2070_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LA1RF_1RF---_0RG1LA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2070_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LE0RG_1RC0LC_0RA---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2070_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LE0RG_1RC0RG_0RA---_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2070_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LE0RG_1RC1LF_0RA---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2070_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RF_1LE0RG_1RC1LG_0RA0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
