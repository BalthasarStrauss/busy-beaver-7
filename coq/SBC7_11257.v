(* SBC7_11257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11257_00 : ~halts (TM_from_str "1RB1RD_0RC0LB_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11257_01 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=101011 d1a=101 *)
Lemma sbc7_11257_02 : ~halts (TM_from_str "1RB1RD_0RC0LC_0LD0RF_1LE0LD_0LF1LA_1RA1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_11257_03 : ~halts (TM_from_str "1RB1RD_0RC0LC_0LD0RF_1LE0LD_0LG1LA_1RA---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_11257_04 : ~halts (TM_from_str "1RB1RD_0RC0LC_0LD0RF_1LE1LG_0LG1LA_1RA---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_11257_05 : ~halts (TM_from_str "1RB1RD_0RC0LC_0LD0RG_1LE1LF_0LF0RD_1LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11257_06 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LG_1RE1LD_1RA1RF_1LB0RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11257_07 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0RF_1LE1RG_0LA1LA_0RB1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11257_08 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RF_1LB0LD_0LC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11257_09 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LA1LF_1RC0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_11257_10 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LB0LF_0RB1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_11257_11 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LB0LF_1RE1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_11257_12 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1RF1LF_0LC0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11257_13 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_1LA1LF_1RC0LE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11257_14 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_1LB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
