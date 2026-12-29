(* SBC7_1070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_1070_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RA_0LE1RF_1LB0LF_0RG0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=1 *)
Lemma sbc7_1070_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RB_0RE0RA_1LF0LD_0LG0RA_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1070_02 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1RD_0RE1LB_1RF0RB_1LC0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1070_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LC0LD_0LE1LD_1RA1RB_0LE0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1070_04 : ~halts (TM_from_str "1RB---_1RC1RF_1LC1RD_1RA0LE_0LD1LE_1RG0RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1070_05 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LC_0LE1LD_1RA1RF_0RC0RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1070_06 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LC_1RE1LC_0LA0RB_---0RG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1070_07 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_0RF0LE_0RA0LC_0LE0LG_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1070_08 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RE_1LG0LE_1LD0RF_1RE1RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_1070_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_0LA1LF_1RB0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_1070_10 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_0LA1LF_1RB0RG_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_1070_11 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_0LD1LF_1RB0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_1070_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_0LF1LF_1RB0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_1070_13 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_1LD1LF_0LG0RD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_1070_14 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_1LD1LF_1RB0RD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
