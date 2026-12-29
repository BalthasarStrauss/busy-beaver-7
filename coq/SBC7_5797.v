(* SBC7_5797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_00 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE0RF_1RB1LC_---0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_---0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1LC_1LB1LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1RC_1RB1RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_02 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1LC_1RB1LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1RC_1LB1RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_03 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1RG_0RF1LC_0LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1LG_0LF1RC_0RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_04 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1RG_1RF1LC_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1LG_1LF1RC_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_05 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_0LE1RG_1RF1LC_0RC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_0RE1LG_1LF1RC_0LC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_06 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RB_1LE1LG_0RB1RF_1LC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LB_1RE1RG_0LB1LF_1RC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5797_07 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RG_1LE0RF_0RB0RF_---0LC_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5797_08 : ~halts (TM_from_str "1RB0RE_0RC0LB_0LD0LB_1LE---_1RF1LC_1RG0RF_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5797_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_0LD0LB_1LE---_1RF1LC_1RG0RF_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5797_10 : ~halts (TM_from_str "1RB0RE_0RC0LB_0LD0RG_1LE0RB_1RC1LF_0RB1RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5797_11 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_0LE---_1LF0RD_1RG0LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5797_12 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0LG_0LC---_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5797_13 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0LG_0LC---_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5797_14 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RF_0LA0RG_0LC---_0RD1RG_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
