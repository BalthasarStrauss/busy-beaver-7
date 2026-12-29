(* SBC7_2945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_2945_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RE_1LE1LF_1LA1RA_0RF0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2945_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_0LE1LF_1LA1LC_1RG---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2945_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_0LE1LF_1LA1LF_1RG---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2945_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_0LE1RD_1LA1LF_1RG---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_2945_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE0LF_0RD0LB_1LA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_2945_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE0LF_0RD0LB_1LA1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2945_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE0LF_0RD0RB_1LA0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_2945_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE0LF_0RD0RB_1LA1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2945_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD0RF_1LE1RE_0LA0LA_1RA---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
