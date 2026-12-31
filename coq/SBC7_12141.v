(* SBC7_12141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12141_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_1RG0RB_0LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12141_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_1RG0RB_1LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12141_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE0LG_0LA1LE_0RD0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11111 *)
Lemma sbc7_12141_03 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_0LE1LE_1RE1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_04 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_05 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_06 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA0LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_07 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_08 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_09 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE0RC_1RA0LC_0RA1LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_10 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE1LE_1RA0LC_0RA0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_11 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE1LE_1RA0LC_0RA0LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_12 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE1LE_1RA0LC_0RA0LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_13 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE1LE_1RA0LC_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12141_14 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LF_1LE1LE_1RA0LC_0RA1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.
