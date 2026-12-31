(* SBC7_11385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_0LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_1LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_11385_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_0LB0RC_1RA0RE_0RG---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11385_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_1RC0LB_0RA0RE_0RG---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11385_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RE1LD_1RC0LB_1RA0RE_0RG---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11385_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RF0RA_1LE0RG_1LF0LD_0LC1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11385_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RG0RA_1LE0LA_1RC0LD_0RC1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11385_11 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LB0RA_1LE---_1RC0LF_1LE0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11385_12 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LB0RA_1LE---_1RC0LF_1LE0LA_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11385_13 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LB0RA_1LE0LA_1RF0LD_---0RA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11385_14 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LD1LB_1RE1LB_0RF0RE_0RA0LE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
