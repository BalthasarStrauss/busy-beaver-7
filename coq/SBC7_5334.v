(* SBC7_5334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5334_00 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_0RE1RE_1LF0LE_0LA1LF_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5334_01 : ~halts (TM_from_str "1RB0RC_1RC0LA_0LD0LB_1RF0RE_0RD---_1LG1RB_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_02 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD0RF_0LE---_1RF0LF_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5334_03 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD1LG_1LE0RB_1LF0LE_1RA0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5334_04 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD1LG_1LE0RB_1RA0LF_1LE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_05 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD0RE_1RE1LB_---1RF_0RG0RA_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5334_06 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD0RF_1LB0RE_1RG0LD_1RD---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=101000 d1a=1 *)
Lemma sbc7_5334_07 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD0RG_1RE0LD_0LF0RA_1LC1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;0;0] [1;0;1;0;0;0] [1;0;1;1;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_5334_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_0LD1RF_1LE1RD_---0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB0RA_1RG---_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1LG_0RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5334_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LC_1LE1RF_0LB1RG_0RE1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LD_1LE1RF_0LB0LG_0RA---_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5334_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD0LD_1LE1RF_0LB0RC_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
