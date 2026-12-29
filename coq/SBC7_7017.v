(* SBC7_7017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7017) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_00 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_0LF0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_01 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_0RD0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_02 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_1LB0LF_0RE1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_1LB0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_04 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_1RC0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7017_05 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_0LE0RB_1RG0LF_1RB1LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7017_06 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_0RE0RC_0LF---_1LE1LG_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7017_07 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_1LE0RG_0LF---_0LD0LA_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7017_08 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RD0RB_1RE0LF_0RF0RC_0LG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7017_09 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7017_10 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_0LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7017_11 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7017_12 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7017_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE0RD_0RC1RC_0RF0LF_1LG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101 d1=111 d1a=11 *)
Lemma sbc7_7017_14 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RE1RD_1LD0RB_1RF0LF_1LE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.
