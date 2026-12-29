(* SBC7_5442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5442_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LA_1LE1RG_0LB1LE_0LD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_01 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LA_1LE1RG_0LB1LE_0LD---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_02 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LA_1LE1RG_0LB1LE_0LD---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_03 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LC_1LE1RG_0LB0LA_0LD---_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5442_04 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LE_1LE1RG_0LB1RG_0LD---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_05 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD0LF_1LE1RG_0LB0LA_0LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_06 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD1LG_1LE1RB_0LB0RF_0LD0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5442_07 : ~halts (TM_from_str "1RB0RC_1RC0RF_0RD1LG_1LE1RB_0LB1RF_0LD0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5442_08 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LC1RD_1LE0RD_1RF0LD_0LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5442_09 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD---_1RF0LE_1LD1RE_0LE0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5442_10 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD0LF_1LC1RE_1RD---_1RG1LF_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5442_11 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD1RF_0LE1LD_1RB1RC_0RE0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5442_12 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD1LE_1LE1RB_0LF0RA_1RC0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5442_13 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RB_1LE0LC_0LF1LE_1RA---_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5442_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RB_1RE0LC_0LF1LE_1RA---_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
