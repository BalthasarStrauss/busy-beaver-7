(* SBC7_5332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5332_00 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RB1LE_1LC0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5332_01 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RB1LE_1RD0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5332_02 : ~halts (TM_from_str "1RB0RC_1RC---_0RD---_1LE1RF_0LF0RA_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5332_03 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LB_0RE0RC_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD0RB_0LE0LC_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5332_04 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LD_1RE0RA_0LF0LF_1RA1LG_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5332_05 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LD_1RE0RA_0LF0RG_1RA1LG_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5332_06 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0RG_1RE1RA_1LF1LF_0LG1LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5332_07 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LD_1LE0LA_0LF0RG_1LC1LA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_0LD1RD_1RE0RA_0RF0LG_1RC1RA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5332_08 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LE_1LE1RG_0LF0RA_1RC0LC_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5332_09 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LE_1LE1RG_0LF0RA_1RC0LC_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5332_10 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LF_0LE1RG_0LF1RC_1RD1LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5332_11 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RG_1LE1RF_0LA1LE_1RD0LE_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_5332_12 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RG_1RE1RA_1LF1LF_0LG1LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5332_13 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RA_0LA0LE_0LD0LF_1LG1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LA_0RA0RE_0RD0RF_1RG1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5332_14 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RA_0LA0LE_1LC0LF_1LE0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LA_0RA0RE_1RC0RF_1RE0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
