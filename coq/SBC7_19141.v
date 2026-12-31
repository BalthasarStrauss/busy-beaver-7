(* SBC7_19141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_19141_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LF_0RA1LA_0LG0LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA0LD_0LG0LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA1LA_0LG0LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA1LA_0LG0LB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA1LA_0LG0LB_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA1RF_0LG0LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19141_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_0RA1RF_0LG0LB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19141_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_0LE0LG_1RF0LG_0RA---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19141_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_0LE1LB_1RF0LG_0RA---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19141_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_0LE1RD_1RF0LG_0RA---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19141_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LC0LD_1LE1LG_0RA1RC_0LG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19141_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1RD1RA_0LA0RA_0LA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19141_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1RD1RA_0LA0RA_0LA1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19141_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1RD1RA_1LC0RA_0LA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19141_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1RD1RA_1LC0RA_0LA1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
