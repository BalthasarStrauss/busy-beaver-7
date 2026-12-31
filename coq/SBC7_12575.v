(* SBC7_12575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LC_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_01 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LC_0RA0RF_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LE_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_03 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LE_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_04 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD---_1RF1LE_0LD1LE_0RA0RF_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_05 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD0RF_1RF1LE_0LD1LF_0RA---_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_06 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD0RF_1RF1LE_0LD1LF_0RA---_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12575_07 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD1LC_1RF1RE_0LC---_0RA0RF_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD1LE_1RF1LC_0LD---_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD1LE_1RF1LC_0LD---_0RA0RF_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_10 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD1LE_1RF1LC_0LD---_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12575_11 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD---_0RE1LG_0LF0RA_1RE0LG_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=101011 d1a=101 *)
Lemma sbc7_12575_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0LD_0LE0RA_1LF0LE_0LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=1 *)
Lemma sbc7_12575_13 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0RB_0LE0RA_1LF0LC_0LA0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12575_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0RB_0LE0RA_1LF0LC_1LA0LE_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
