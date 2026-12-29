(* SBC7_4640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4640_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1RD_1LE1LE_1LF0RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4640_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1RD_1LE1LE_1LF1RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4640_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_0LE1RA_1LG0LF_0RB1RC_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4640_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_1LE0LE_1RA0LF_1LD1LD_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4640_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_1LE1RB_1RA0LF_1LD1LD_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4640_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE---_0LF0LF_1RA1RG_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE0RE_1RF0LC_0RA0LG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE0RE_1RF0LC_1LG0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE1RB_1RF0LC_---0RA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE1RB_1RF0LC_---0RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4640_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE1RE_0LF0LF_1RA1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE1RE_1RF0LC_0RA0LG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4640_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LB_1LE1RE_1RF0LC_0RA0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4640_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LC_1LE1RG_1RA1LF_0RC1RB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4640_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RE_1LE---_1RA0LF_0LB0LB_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
