(* SBC7_10197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_00 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LA_0RF1RF_0LA0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10197_01 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LA_0RF1RF_0LA0RB_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10197_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LC_0RF1RF_0LA0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10197_03 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LC_0RF1RF_0LA0RB_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_04 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LE_0RF1RF_0LA0RB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10197_05 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0LE_0RF1RF_0LA0RB_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10197_06 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0RA_0RF1LD_0LA0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10197_07 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0RA_0RF1LD_0LA0RB_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10197_08 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC0LG_0RF0LA_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_10 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC0LG_0RF0LC_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC0LG_0RF1RF_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0LA_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10197_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0LA_1RC0RD_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10197_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0RF_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
