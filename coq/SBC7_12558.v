(* SBC7_12558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12558_00 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD1RG_---0LE_1RF0LF_0LB1LD_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12558_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LE_0LC---_1LF1LC_1RA1LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12558_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LE_0LC0LF_1LF0RD_1LC0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12558_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LE_1LC0LF_1LF0RD_1LC0RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12558_04 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LE_1LC0LF_1LF0RD_1LC0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_12558_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LF_1LE0RA_1RG1LF_1LD0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_12558_06 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1RE_1LC1LF_1RA0LD_---1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12558_07 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1RE_1LC1LF_1RA0LD_---1LE_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12558_08 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD---_1RF1LE_0LD0RF_0RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12558_09 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD---_1RF1LE_0LD0RF_0RA0LB_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12558_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12558_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12558_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12558_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12558_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
