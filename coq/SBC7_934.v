(* SBC7_934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_934_00 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LB_1RE0RD_1LC1RF_0RG0RC_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=0110 d1a=011 *)
Lemma sbc7_934_01 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LE_1LC0RB_1RA0RF_0LD1LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RE_1RC0LB_1LA0LF_0RD1RG_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;1;1;1] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_934_02 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1RB_1LB0RF_0LG1LD_0RB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_934_03 : ~halts (TM_from_str "1RB---_1RC0LF_0LC0RD_1RE0LG_1LB1RC_1LD0LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RC0LD_1LE0RG_1RB1LC_1RD0RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_934_04 : ~halts (TM_from_str "1RB---_1RC0LF_0LC0RD_1RE1RA_1LF0RG_1LB1RF_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_934_05 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0LF_0LB0RE_1LF1LE_0LG0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0RF_0RB0LE_1RF1RE_0RG0LA_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_934_06 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0LG_1LB0RE_1RD1LC_1LC0LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0RG_1RB0LE_1LD1RC_1RC0RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_934_07 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1RG1LE_1LC1LA_0LC0RD_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LG_1LG1RE_1RC1RA_0RC0LD_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_934_08 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LA_1LE1RG_0LB0RC_0RD1LE_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_934_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LC_1RE0RC_1RF0RG_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_934_10 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LC_1RE0RC_1RF1RB_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_934_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LD_1RE0RA_1RF0LG_0LE1LB_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_934_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LF_1RE0RC_1RF0RG_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_934_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LF_1RE0RC_1RF1RB_0LG0LC_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_934_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LG_0RE0LF_1LC1RA_1RE0LB_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
