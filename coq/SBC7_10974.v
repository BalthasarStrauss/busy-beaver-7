(* SBC7_10974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10974_00 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_0RD1LG_0RA1LF_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10974_01 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_0RD1LG_0RA1RC_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10974_02 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_1RF1LG_0RA1LF_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10974_03 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1LC0RF_1RF1LG_0RA1RC_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10974_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RG_0LE0LE_0LF1LE_1RF1RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10974_05 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RG_0LE0LE_0LF1LE_1RG1RC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_06 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1LF_0RE0LE_1LB1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_07 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LE_0RF0RG_1LC1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_08 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_09 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_10 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_11 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_12 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LC1RB_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_13 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10974_14 : ~halts (TM_from_str "1RB1RC_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
