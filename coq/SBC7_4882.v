(* SBC7_4882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4882_00 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1LE_0LG1RC_---1LF_1RA0LC_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4882_01 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF0LE_1LD1RC_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4882_02 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF0LE_1LD1RE_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_4882_03 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF1LE_0RE0LC_0RB1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4882_04 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RG_1RA1LE_1RB0LF_1LD0LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4882_05 : ~halts (TM_from_str "1RB0RA_1RC0RD_1RD0LF_1LE---_1RA0RC_0LG1LC_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_06 : ~halts (TM_from_str "1RB0RA_1RC0RE_0LD1RG_0RA1RE_1LF0LD_1RA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_07 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LE_0LE---_1LF0LG_1RA0LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_08 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LE_0LE---_1LF0LG_1RA0LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_09 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LE_1LB---_1LG0LF_0RA1RE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_10 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LE_1RE1RG_1LF1LC_1RA0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4882_11 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LG_1RE1RB_1LF---_1RA0LG_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_4882_12 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LC_1RA0LC_1RF1LA_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4882_13 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LF_1RA1LE_0RC0LF_1LG---_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4882_14 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LF_1RA1LE_0RC0RC_1LG---_1LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
