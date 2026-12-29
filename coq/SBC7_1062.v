(* SBC7_1062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1062_00 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RA1LC_0RB0RF_1RG0RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_1062_01 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1RE_1LG1LE_0RG0LF_0LD0RA_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_1062_02 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LD_0LE0RA_1LF0LE_0LG1LB_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_1062_03 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LD_0LE0RA_1LF1LG_0LG0RE_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_1062_04 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LD_0LE0RA_1LF1LG_0LG1LB_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1062_05 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LF_1LA0LA_1LC0RG_0LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_1062_06 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE0RD_1LF1RA_1RE0LG_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_1062_07 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE0RD_1LF1RA_1RE0LG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_1062_08 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE0RD_1LF1RA_1RE0LG_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1062_09 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE1LF_1LF1RA_1RE0LG_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1062_10 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE1LF_1LF1RA_1RE0LG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1062_11 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE1LF_1LF1RA_1RE0LG_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_1062_12 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_0LE1RA_1LF0LG_0RE0LE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1062_13 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_1LA0RA_1LF1RE_1RD0LG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_1062_14 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0RB_1RE0RA_1LF1RE_1RD0LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
