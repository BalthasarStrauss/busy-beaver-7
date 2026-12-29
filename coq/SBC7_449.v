(* SBC7_449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_449_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RF1RD_0LE1RE_0RA1LB_0RG0RF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_449_01 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1RC_1LE0LB_1RF0RA_0RB0RG_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_449_02 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1RD_0RB0RA_1RF1LB_1RC0RF_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_449_03 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1RD_0RB0RA_1RF1LB_1RC0RF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_449_04 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1RD_0RB0RA_1RF1LB_1RC0RF_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_05 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LB1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_06 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LC1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_07 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LC1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_08 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LC1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_0LG1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1LF1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RB1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_12 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RG1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_13 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RG1RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_449_14 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_1RE1RA_1RF0LF_1LB0RD_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
