(* SBC7_8294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8294_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LA1LD_0RC0RF_1RG0RC_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8294_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LA1LD_0RC0RF_1RG0RC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_8294_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LE0LA_1RF0LG_0RC0RB_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8294_03 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LG0RC_0RF0LA_0RC1RB_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_8294_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0LG0RC_0RF0RD_0RC1RB_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_8294_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0RB0LE_0RF1LF_0LA0RG_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_8294_06 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_0RE0LA_1RG1LF_0LE1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_8294_07 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_1LG0LE_0RG0LF_0RD1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_8294_08 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_0RB0LA_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8294_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RB0LA_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_8294_10 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RB0LA_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_8294_11 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RF0LA_1RG0LA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_8294_12 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_0LE0LA_1RF0LA_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8294_13 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_1LE0LA_1RF0LC_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8294_14 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_1RE0LA_0LG0LF_1RG0LD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
