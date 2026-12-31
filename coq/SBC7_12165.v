(* SBC7_12165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_00 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LE_1RE1LC_0LB0RA_---0RB_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12165_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LF_1RA0LE_1LG0RF_0RD---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_02 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_---0LE_1LF1LE_1RC0LE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_03 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RC0LE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RF0LE_1LD0LC_0LD1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_05 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_0RF0LE_1LD0LE_0LE1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12165_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1LE0LD_0LF1LF_1RB0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LA_1RE0RD_0RF1RF_1LB0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12165_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RA0LE_0RF0LE_0LC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12165_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LD0RF_0LD---_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12165_09 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LD0RF_0LD---_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12165_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LD1LF_1RE0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12165_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LF0LC_1RC0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12165_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LF0LC_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12165_13 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LF0LE_1RC0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12165_14 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RC0LE_1LG1RF_0LG---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
