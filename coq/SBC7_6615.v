(* SBC7_6615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_6615_00 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RD_0LE0LF_1RF0LC_1RA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6615_01 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LB_1LE1RA_0LF1LE_1RC0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6615_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LB0LF_1RG0LD_1LE---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_03 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6615_05 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0RA_1LE0LF_---0RF_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6615_06 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0RF_1LE1LC_1RC0LD_1RA0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6615_07 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1LF_0RE1LC_0LF1RA_0LC1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6615_08 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1LG_1LE---_1RA1RF_1RF0LC_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6615_09 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_0RE1LE_1LA0RG_1LC1RD_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6615_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE1LD_1RB0LD_1RA1RD_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE1RD_1RB0LD_1RA0LB_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE1RD_1RB0LD_1RA0LB_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE1RD_1RB0LD_1RA0LB_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6615_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE1RD_1RB0LD_1RA0LB_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
