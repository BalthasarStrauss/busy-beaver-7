(* SBC7_11433.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11433) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LD_1RC0LD_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LD_1RC0LD_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11433_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LE_0LA0LD_0RC0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11433_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LE_0LA0LD_0RC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_11433_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LE_0LA0LD_0RC1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=11 *)
Lemma sbc7_11433_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA0RA_1LE1LF_---0LD_0LA1RG_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11433_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA1RA_1LE---_0LA1LF_0RC0RG_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11433_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LA1RA_1LE---_0LA1LF_0RC0RG_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11433_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG0LE_0LF1LE_0RG0RC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LC0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LC0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LE0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LE0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11433_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RG1LE_0LD1RB_0LE0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
