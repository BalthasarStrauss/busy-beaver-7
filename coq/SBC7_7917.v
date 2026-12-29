(* SBC7_7917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_7917_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0LC_0RG0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7917_01 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0LC_0RG0LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7917_02 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0LD_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7917_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RD_0RG0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7917_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RD_0RG0LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7917_05 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LG0LA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7917_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LG0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7917_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LG0LE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7917_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LG0RG_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7917_09 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_0LG1LC_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7917_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD0RG_1LC0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7917_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1LD_0RG0LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_7917_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1LD_0RG0LE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7917_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1RB_0LG0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7917_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA1RF_0RD1RB_0LG0LA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
