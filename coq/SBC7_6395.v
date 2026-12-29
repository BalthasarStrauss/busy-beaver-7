(* SBC7_6395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1LC_0LC---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1LC_0LC---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1LG_0LC---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6395_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1RA_0LC---_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6395_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LD_1LC0RG_0RA---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1RD_0RB1LC_0LC---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1RD_0RB1LC_0LC---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_6395_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE0RE_0LB1RC_0RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001100 d1=011100 d1a=01 *)
Lemma sbc7_6395_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE0RE_0LB1RC_0RG---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;0;0] [0;1;1;1;0;0] [0;1;0;1;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RD1RG_0LC---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6395_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_1RA1RG_0LC---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6395_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1RE1LC_0RE1LF_0LC---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6395_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LD_1RD0LB_0LG---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6395_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LD_1RD0LB_0LG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6395_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA1LD_0RE0LD_1RD0LB_0LG---_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
