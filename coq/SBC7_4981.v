(* SBC7_4981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_00 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD0RF_1LE1RG_1RC0LD_1RA---_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD0RF_1LE1RG_1RC0LD_1RA---_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD0RF_1LE1RG_1RC0LD_1RA---_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_0LD1RF_1RE0LB_1LE0LF_1RB0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_04 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD0RE_0LE---_1RA1RF_1LG1RD_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_05 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE---_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_06 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE---_1RB0LF_0RC1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_07 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0LE_1RB0LF_1RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0LE_1RB0LF_1RC1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_09 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0LF_1RB1LF_0LE1RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RA_1RB0LF_0RC1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_11 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RA_1RB0LF_0RC1RD_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4981_12 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RF_1RB0LF_1RC1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4981_13 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RF_1RB0RF_0LC0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4981_14 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RE_0LE0RF_1RB1RC_---0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
