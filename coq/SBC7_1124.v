(* SBC7_1124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_1124_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0RD1RB_1RE0LF_1LD0LC_1LE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1124_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_0LE0RD_1RA0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1124_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD---_0LE1RA_1RA0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1124_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF0LB_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1124_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF0RD_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1124_05 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF0RD_1RC1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1124_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF1LA_0RE1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1124_07 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0LE_1LA---_1LF1RC_1RB1LF_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_1124_08 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1RC_0RE0RA_1RF0LF_1LE1LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1124_09 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0LA_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1124_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0LA_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1124_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0LA_1RE1RG_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1124_12 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0LD_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1124_13 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1124_14 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LG_1RE0LA_0RF---_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
