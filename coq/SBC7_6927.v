(* SBC7_6927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6927_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_1RE1RE_1LF0RB_0LD0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6927_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RE_0RG0LE_0LD1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LA1LE_1LC1RA_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LA1LE_1RA0LC_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LA1LE_1RA1RA_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LA1LE_1RG1RA_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_0RG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_13 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RB1RA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6927_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RF_---0LE_0LF1LE_1RG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
