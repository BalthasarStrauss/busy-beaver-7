(* SBC7_7452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7452_00 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LA1RG_0LE0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RA1LG_0RE0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_7452_01 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LF_0LF1LG_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RF_0RF1RG_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_7452_02 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC0LG_0RE1LF_0LA---_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC0RG_0LE1RF_0RA---_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7452_03 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LE1RD_0RC1LF_0LA0RG_0LE0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RE1LD_0LC1RF_0RA0LG_0RE0LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7452_04 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF0RD_0LE1RA_0RC0LF_0LG---_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF0LD_0RE1LA_0LC0RF_0RG---_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7452_05 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF0RD_1RE0LC_0RB0RG_1LD0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF0LD_1LE0RC_0LB0LG_1RD0LA_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_7452_06 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF0RD_1RE0LC_0RB0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF0LD_1LE0RC_0LB0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7452_07 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF1RD_0RE1LB_0RC0LD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF1LD_0LE1RB_0LC0RD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7452_08 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF1RD_0RE1LB_0RC0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF1LD_0LE1RB_0LC0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7452_09 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF1RD_0RE1LB_1LB0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF1LD_0LE1RB_1RB0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7452_10 : ~halts (TM_from_str "1RB1LC_0LC1LD_1LF1RD_0RE1LB_1LD0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RD_1RF1LD_0LE1RB_1RD0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7452_11 : ~halts (TM_from_str "1RB1LC_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7452_12 : ~halts (TM_from_str "1RB1LC_0LC1LE_0LE1RD_0RC1LB_0RF0LG_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_0RE1LD_0LC1RB_0LF0RG_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_7452_13 : ~halts (TM_from_str "1RB1LC_0LC1LE_0RF1LD_1LE0LE_0LB0LG_0RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_0LF1RD_1RE0RE_0RB0RG_0LA1LC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7452_14 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LF1RD_0RE1LD_0RC0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RF1LD_0LE1RD_0LC0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.
