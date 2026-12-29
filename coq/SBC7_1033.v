(* SBC7_1033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1033_00 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_1LA0LE_0LC1LD_1RC1RF_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1033_01 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_1LG0LE_0LD0RF_1RC0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_1RG0RE_0RD0LF_1LC0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1033_02 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_1LG0LE_0LD0RF_1RC0LA_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_1RG0RE_0RD0LF_1LC0RA_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1033_03 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_1LG0LE_0LD1LA_1RC0RC_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_1RG0RE_0RD1RA_1LC0LC_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1033_04 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0RG_1LG0LE_0LD1LA_1RC0RF_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0LG_1RG0RE_0RD1RA_1LC0LF_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1033_05 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RE_1RC1LD_1RF0RC_0RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_1033_06 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_1RC0LE_0RF1RA_1RD0LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1033_07 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_0RE0LD_1LF1RA_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1033_08 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_0RE0LD_1LF1RA_0LC0RG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1033_09 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_0RE1RF_1LF1RA_0LC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1033_10 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LD_0RE1RG_1LF1RA_0LC0RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1033_11 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1LE0LG_0LA0LB_0LC1LE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RG_1RE0RG_0RA0RB_0RC1RE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_1033_12 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1LE1RB_0LA0LB_0LG0RC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_1033_13 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE0RE_1LF1RB_1LG1RG_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_1033_14 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE1LB_1LC0RA_0RD1RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.
