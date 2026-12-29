(* SBC7_1072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_1072_00 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RE_0LE0LF_1LA1LF_0RG0LD_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1072_01 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RG_0LE0LE_0LC1LF_1RB1LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1072_02 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RG_0LE1LD_1RA1LD_0RE1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_1072_03 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RG_0RE0RA_1LF1RF_0LG0LB_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1072_04 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1LE_1LC0RA_0LD0LC_1RG0RC_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD1RE_1RC0LA_0RD0RC_1LG0LC_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1072_05 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_1RA1RE_0LF0RB_0LD1LF_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1072_06 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LC_1RA1RE_1LF0RB_1RD0LC_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1072_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LD_1RF1LE_0LD0RF_0RB0LB_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_1072_08 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LG_0LF0LE_1LC0RF_1RG0RA_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1072_09 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LG_1RF1LE_1LB0LC_0RA0RF_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1072_10 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB0LE_1RA0RF_1LC1RB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1072_11 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB0LE_1RA0RF_1LC1RB_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1072_12 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB0LE_1RA0RF_1LC1RB_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1072_13 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB0LE_1RA0RF_1LC1RB_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1072_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RA_0LB1LE_1RF0LD_1LC1RB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
