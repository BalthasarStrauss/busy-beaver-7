(* SBC7_6441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RD_1LE1RG_0LB---_0RD0LE_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RD_1LE1RG_0LB0RF_0RD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_02 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RE_1LE1RG_0LB---_0RD0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_03 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1LE1RB_0LB0RA_0RD1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_04 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1LE1RB_0LB0RA_0RD1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6441_05 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD1RG_1LE1RG_0LB---_0RD0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_06 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD---_0LB0RE_1RA1LA_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_07 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD---_1LA0RE_1RA0LF_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD---_1LA0RE_1RA1LA_0RD1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_09 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_---0LE_1RF0LB_0RG1LC_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RG_1RE0LD_0LA0RB_0LC---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6441_11 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RE_0RE0LE_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6441_12 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LG_0LE---_1RG0LF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6441_13 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LG_0LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6441_14 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0LG_1LE---_1RG1RF_1LE1LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.
