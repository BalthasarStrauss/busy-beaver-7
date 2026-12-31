(* SBC7_8365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8365_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8365_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RD_0LE0RA_1LA0RF_1RG---_1RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8365_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RD_0LE0RA_1LA1RF_0RG---_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_8365_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RE_---0LE_0RF1LF_0LA1RG_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8365_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RF_0LE0LE_1LA1RF_0RD0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_8365_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1LE_0RF0LF_1LG1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_8365_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1LE_0RF0RG_0RB1RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_8365_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1LE_0RF0RG_1LB1RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_8365_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1LE_1LF0RF_1LG1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_8365_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1RE_1LE1LF_0LG0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8365_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RE_0LC0RG_1RF1RA_0LA1LF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8365_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RG_0RE1LD_1RF0LF_1LA---_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8365_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RG_0RE1LD_1RF0LF_1LA---_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8365_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1LB_0RE0RA_1RF0LE_0LG---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8365_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1LB_0RE0RA_1RF0LF_0LG---_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.
