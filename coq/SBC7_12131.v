(* SBC7_12131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_00 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_0LE---_1LB1LE_1RG0RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_01 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_0LE---_1LB1LE_1RG0RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_0LE---_1LB1LE_1RG0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LE---_1LB1LE_1RG0RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12131_04 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LE---_1LB1LE_1RG0RG_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_05 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1LE---_1LB1LE_1RG0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12131_06 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RA_0RF0LE_1LB1RD_0RC1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_12131_07 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RA_1LE0LE_1RA1LC_1RC0RG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12131_08 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RF_1RA0LE_1LC1RC_---0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_09 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RA_---0LE_1LB1LE_1RG0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_10 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RA_---0LE_1LB1LE_1RG0RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_11 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RF_---0LE_0LA1LE_1RB0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12131_12 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RF_---0LE_0LA1LE_1RB0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12131_13 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RF_0LB1RE_0RC0LD_0RG---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12131_14 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD---_0LB1RF_0RA1LD_1RG1LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
