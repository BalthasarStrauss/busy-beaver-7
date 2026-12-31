(* SBC7_11197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11197_00 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1LA0LE_---1LD_0RG0LG_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11197_01 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1LA0LE_0LA1LD_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11197_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1LA0LE_1LD1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11197_03 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD0RA_1RE0LF_0LD---_1RA1LG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11197_04 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD0RA_1RE0LG_0LF---_0LA0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11197_05 : ~halts (TM_from_str "1RB1RC_1RC1RB_1RD0RA_1RE1RE_0LF---_0LA0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11197_06 : ~halts (TM_from_str "1RB1RC_1RC1RC_0RD1RE_1LB1RA_1LF---_1RD0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11197_07 : ~halts (TM_from_str "1RB1RC_1RC1RC_0RD1RE_1LD1RA_1LF---_1RD0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_08 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_0LE0RG_1LF1RE_0RE0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_09 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_0LE0RG_1LF1RE_0RF0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_10 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_1LE0RF_0RE0LF_1RA0LG_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_11 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_1LE0RF_0RE0LF_1RA0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_12 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_1LE0RF_0RG0LF_1RA0LG_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11197_13 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_1LE0RF_0RG0LF_1RA0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11197_14 : ~halts (TM_from_str "1RB1RC_1RC1RC_1RD---_1LE0RG_1RE0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
