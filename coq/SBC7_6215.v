(* SBC7_6215.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6215) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6215_00 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6215_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RF_0LE---_1RB0LB_1RG0RB_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6215_02 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6215_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6215_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6215_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE0RB_1RF0LB_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6215_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE0RB_1RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_07 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_08 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_09 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_10 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_11 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LC_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_12 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LC_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_13 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6215_14 : ~halts (TM_from_str "1RB0RF_0RC1RE_0LD0LB_0LE0LG_1RF1LC_0RA0LC_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
