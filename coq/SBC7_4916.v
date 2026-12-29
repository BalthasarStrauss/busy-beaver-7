(* SBC7_4916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4916_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1RE_1LC1LF_1RA0LD_---0RG_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4916_01 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LC0RD_1LE1LD_1LF0RG_1RA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4916_02 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD---_---1LE_1RA1LF_1RE0LB_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4916_03 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD---_1RA1LE_0LF0LF_1LD1RG_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4916_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD---_1RA1LE_1RA1LF_1RE0LB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4916_05 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LD_1RA1LE_1RE0LF_0LC1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4916_06 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LE1RD_1RB1LF_---0LC_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_4916_07 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LF1RE_0RC---_1RA1LG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4916_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LF1RE_0RC0LC_1RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4916_09 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0LE_1LF1RE_0RC0LE_1RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4916_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RE_---1RE_1LF0LC_1RA1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4916_11 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RE_1LF0RE_1LD0LC_1RA0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4916_12 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD0RF_1RA1LE_1RE0LF_0LC1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4916_13 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1LE_1RF1RE_1LC0LE_1RA1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4916_14 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RF_1LE1RD_1LB0LD_0RA0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.
