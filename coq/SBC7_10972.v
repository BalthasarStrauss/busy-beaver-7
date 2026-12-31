(* SBC7_10972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_00 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LD0LE_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10972_01 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LD0LE_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_02 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LD0LE_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10972_03 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LD0LE_0RG1RB_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_04 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1LG0LC_0RD1RB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_05 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RB0LC_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RB0LC_0RG0RD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_07 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RB0LC_0RG1LD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_08 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RB0LC_0RG1RD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RB0LC_0RG1RG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RD0LC_0RG1RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10972_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA0RE_1RF0LC_0RG1RA_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_---0LF_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0LF0LD_0RG1LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10972_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RF_0LA1RE_0RD0LF_0RG1LD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
