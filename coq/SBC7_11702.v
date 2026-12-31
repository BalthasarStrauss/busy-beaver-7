(* SBC7_11702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11702_00 : ~halts (TM_from_str "1RB1RE_1LC---_0LE0RD_1LC0LD_1RF0RG_0RA0RA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11702_01 : ~halts (TM_from_str "1RB1RE_1LC---_0LE1RD_0RB0LD_1RF0RG_0RA0RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11702_02 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0RD_0RG0LE_0LF1LF_1LD0LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11702_03 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1RA0RC_0RD0LF_0LG1LF_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11702_04 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1RA0RC_0RD0LF_1RC1LG_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11702_05 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1LD_1RA0RC_0RD0LF_1RG1LF_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11702_06 : ~halts (TM_from_str "1RB1RE_1LC---_0RA1RD_0LG0RE_0RF0LE_1LD0RC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11702_07 : ~halts (TM_from_str "1RB1RE_1LC---_0RC0LD_1LE1LF_1RF0LD_1LC0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11702_08 : ~halts (TM_from_str "1RB1RE_1LC---_0RE0LD_1LE1LF_1RF0LD_1LC0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11702_09 : ~halts (TM_from_str "1RB1RE_1LC---_0RE1RD_0RG0LA_0LF0RD_1RD1LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_11702_10 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_0RA1LE_0LF0RG_1LC0RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_0LA1RE_0RF0LG_1RC0LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_11702_11 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LB_0LE1LG_1RD0RF_0RA0LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1RB_0RE1RG_1LD0LF_0LA0RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11702_12 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LC_1RE1LF_0RC0RA_0LG0LE_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RD1RC_1LE1RF_0LC0LA_0RG0RE_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11702_13 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RD_0LE0LC_1RF1LC_0RG0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11702_14 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RD_0LE0LC_1RF1LC_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
