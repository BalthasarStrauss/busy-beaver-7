(* SBC7_12370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12370_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12370_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_0RE0LF_0RC0LB_1LD0RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12370_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_0RE0LF_0RC0LB_1LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_12370_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_1RA0LF_0RC0RD_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_12370_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA0LD_1RA0LF_0RD0RD_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12370_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA1LD_0RD0LE_1LF0RG_1LC---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12370_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0LE1RF_1LC0RD_0RG---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12370_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0LE1RF_1LC0RD_0RG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12370_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_0LE1RF_1RD1LC_0RG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF0LB_0LF1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF0LB_1RB1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF0RB_0LF1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF0RB_1RB1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF1LC_0LF1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12370_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF1LC_1RB1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
