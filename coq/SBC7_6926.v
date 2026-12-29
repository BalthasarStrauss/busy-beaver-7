(* SBC7_6926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LD_0RG1LE_1RA0LF_1LB0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LD_0RG1LE_1RA0LF_1LB1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LD_1LF1LE_1RA0LC_1RF1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LE_0RG0LE_0LD1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LE_0RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6926_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LE_1RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6926_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LF_---1RE_0RC0RA_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LF_0RG1LE_1RA0LC_0LD1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6926_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LF_0RG1LE_1RA0LC_0RA1LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6926_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RF_0RA0LE_1LB1LE_---1RD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6926_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RF_1LF1LE_0LC0LE_0RA0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_6926_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA0RF_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6926_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1LE_1RF0LC_1LD0RC_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6926_13 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1LE_1RF0LC_1LD1LD_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_6926_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_1LB1RE_1LF0RB_0LD0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
