(* SBC7_7416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7416_00 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LF_1LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7416_01 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LG_0LB0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7416_02 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LG_1LC0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7416_03 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD0LB_1RF0RE_0RD0LG_1RA0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7416_04 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1LE_0RB1LE_0LG0LF_1RD---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1RE_0LB1RE_0RG0RF_1LD---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7416_05 : ~halts (TM_from_str "1RB1LC_0LA1RG_1RD1LE_0RB1LE_0LG0LF_1RD---_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_1LD1RE_0LB1RE_0RG0RF_1LD---_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7416_06 : ~halts (TM_from_str "1RB1LC_0LB0LC_1LD0RF_1LE0LD_0LF0LA_1RG1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0RC_1RD0LF_1RE0RD_0RF0RA_1LG1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7416_07 : ~halts (TM_from_str "1RB1LC_0LB0RC_0RD1RB_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7416_08 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD---_0LA0RE_1LF0LG_1LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD---_0RA0LE_1RF0RG_1RG0RF_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7416_09 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD---_0LA0RE_1LF1RB_1LG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD---_0RA0LE_1RF1LB_1RG0RF_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7416_10 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD---_0LA0RE_1LF1RB_1LG0LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD---_0RA0LE_1RF1LB_1RG0RF_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_7416_11 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD---_1LE0RG_1LF0LE_0RA0LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD---_1RE0LG_1RF0RE_0LA0RG_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7416_12 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD0LE_0LA0RE_1LF0LG_1LC0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD0RE_0RA0LE_1RF0RG_1RC0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_7416_13 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD0LE_0LA0RE_1LF0LG_1LC0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD0RE_0RA0LE_1RF0RG_1RC0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_7416_14 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD0LE_0LA0RE_1LF1RB_1LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD0RE_0RA0LE_1RF1LB_1RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.
