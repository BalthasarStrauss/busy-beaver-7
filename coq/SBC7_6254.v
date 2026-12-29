(* SBC7_6254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_0LE0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_01 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_0LE0RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_02 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_0LE0RD_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_03 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_0LE0RD_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_04 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_0LE0RD_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_05 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6254_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_07 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_08 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6254_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LB_---0RE_1RF1RA_1RB0RD_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6254_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_0LB0LB_0RA1RC_0RC---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_6254_11 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_0LB0RG_0RA1RC_0RC---_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6254_12 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_0LE0LF_1RA1RE_0RE---_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6254_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB0LF_1RA1RE_0RE---_0LD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6254_14 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE0LD_1LB0LF_1RA1RE_0RE---_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
