(* SBC7_5791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RF_0LC1RD_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RF_0LC1RG_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD0LA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_03 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD0LA_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_04 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD0RE_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_05 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD0RE_0LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_06 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD1LD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_07 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD1LD_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_08 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD1LF_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_09 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD1RB_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5791_10 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RB_0RD1RB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_11 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA1RG_0LC0RC_0RD1RB_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5791_12 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LE0LE_1RE1LC_0RG0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5791_13 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LE0RA_1RE1LC_0RG0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5791_14 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0LA1RE_0LF0LA_1LD0RB_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
