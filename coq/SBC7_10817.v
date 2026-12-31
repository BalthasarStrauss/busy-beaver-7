(* SBC7_10817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10817_00 : ~halts (TM_from_str "1RB1RC_0LA1RB_1LD---_0LG0RE_1RA0RF_1RD0LD_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_10817_01 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10817_02 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_0LE0RA_1LF1RE_0RE0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10817_03 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_1LE0RA_0RG0LF_1RA0LG_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10817_04 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD---_1LE0RA_0RG0LF_1RA0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10817_05 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RF_1LE0RG_1LA1LC_---0LD_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10817_06 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE0RA_1LA0LF_0RE1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10817_07 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE0RA_1LA0LF_0RF1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10817_08 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE0RA_1LA0LF_1RA1LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10817_09 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE0RA_1LA1LF_1LB0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10817_10 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE0RG_1LA0LF_---1LE_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10817_11 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE1LA_1LA0LF_---1LE_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10817_12 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD0RG_1LE1LA_1LA1LF_---0RG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10817_13 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD1RE_1LE0RA_---0LF_0RF1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10817_14 : ~halts (TM_from_str "1RB1RC_0LA1RB_1RD1RE_1LE0RA_---0LF_0RG1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
