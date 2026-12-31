(* SBC7_10721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10721_00 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0LF0LE_0RG0LC_1LE---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10721_01 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0LF0LE_0RG0LC_1LE---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10721_02 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0LF0LE_0RG0LC_1LE---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10721_03 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0LF0LE_0RG0LC_1LE---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10721_04 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0LF0LE_0RG0LC_1LE---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10721_05 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LB0LD_0RF0LB_0RG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10721_06 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10721_07 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD0LF_0LE0RA_0RG1LC_1LC1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10721_08 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD0LF_1LB0RA_0RG0RD_1LC1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10721_09 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD0LF_1LB0RA_1RG0RD_1LC1RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_10721_10 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LB_1RE0LG_1LF0RA_---1LD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10721_11 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LB_1RE1LG_1LF0RA_---0LD_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10721_12 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LC_0LC0LE_0RG1LF_1RG1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10721_13 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LC_0LE0LE_0RG1LF_1RG1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10721_14 : ~halts (TM_from_str "1RB1RB_1RC0RF_0LD0LD_0LE1LD_1RF1RB_1RA0RG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
