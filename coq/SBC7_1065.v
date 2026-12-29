(* SBC7_1065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1065_00 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_0RE1RA_1LF0LG_1RF0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1065_01 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB1RA_1LG0LF_1RB0LB_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1065_02 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB1RA_1LG0LF_1RB1LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1065_03 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LE0LF_0LB0LG_0LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1065_04 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LE0LF_0LB0LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_1065_05 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LE0LF_0LB0LG_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_1065_06 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_0LE0RG_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_1065_07 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LC1RA_1LF0LG_0RF0LE_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110010 d1a=11001 *)
Lemma sbc7_1065_08 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_0RE0RA_1LF0LE_1LB1LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11011 *)
Lemma sbc7_1065_09 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_0RE0RA_1LF0LE_1LB1LB_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1065_10 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_0RE1LC_1LF0LE_1LB1LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1065_11 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_1LE0RB_1RD0LF_1LE1LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1065_12 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RG_1LE1LF_1RF0LD_1LE0RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1065_13 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1LF_1LE0RE_0RG0LC_0LD1RE_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_1065_14 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1LG_1RE0LF_0RF1RA_1LB0RD_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
