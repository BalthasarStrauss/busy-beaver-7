(* SBC7_12470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12470_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12470_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB0RF_0LA1LB_1LB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12470_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB0RF_0LA1LB_1LB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12470_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA---_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12470_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RA1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12470_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RD_0LE---_1LF1LB_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12470_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RF_0LE---_1LF1LB_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12470_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RF_1LB0RF_1LB0LE_1RA0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE0LF_---1LB_1LG0RF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE0LF_---1LB_1RG1RF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1LF_---1LB_---1RA_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1LF_---1LB_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA1LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RG_---1LF_1LC0LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12470_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RG_---1LF_1RC0LE_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
