(* SBC7_10766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10766_00 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD1LF_1LE1RA_0RC---_0LG0RE_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10766_01 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD1LF_1LE1RA_0RC---_0LG0RE_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10766_02 : ~halts (TM_from_str "1RB1RC_0LA0LF_1LD0RD_0LG1RE_0RC0LB_0LG---_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1RD0LD_0RG1LE_0LC0RB_0RG---_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10766_03 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD---_1RE1RF_1LF0RF_0RA1LG_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10766_04 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LE_1LC0RA_1LC0LD_0RD1RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10766_05 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LE_1LC0RA_1LC0LD_0RG1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10766_06 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LE_1LC0RA_1LC0LE_0RG1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_10766_07 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RA_1LE0RC_1LF0LF_0RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10766_08 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RE_1LA---_0RF1RC_1LF1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0LE_1RA---_0LF1LC_1RF1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_10766_09 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RG_1LE0RA_1LF0LF_1RA1LD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10766_10 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1LE_0RE0LB_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10766_11 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD1RB_1LE0RC_1LB1LD_0LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD1LB_1RE0LC_1RB1RD_0RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10766_12 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD0RD_1RF1LE_0RC---_1LB1LA_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD0LD_1LF1RE_0LC---_1RB1RA_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10766_13 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD0RG_---1LE_1LF1LB_0RA1RD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD0LG_---1RE_1RF1RB_0LA1LD_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10766_14 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD1RF_1RF1LE_1LC0RC_0RE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD1LF_1LF1RE_1RC0LC_0LE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
