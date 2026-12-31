(* SBC7_11674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_00 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA1RB_0LF0LE_1LG1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA1LB_0RF0RE_1RG1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_01 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA1RB_0LF0LG_0RD1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA1LB_0RF0RG_0LD1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_02 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA1RB_0LF0LG_1LC1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA1LB_0RF0RG_1RC1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_03 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA1RB_0LF0LG_1RB1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA1LB_0RF0RG_1LB1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_04 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD0RD_0LA1RB_0LF0LG_1RE1LC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD0LD_0RA1LB_0RF0RG_1LE1RC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11674_05 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RA_0LA0RF_1LD0LD_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11674_06 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RA_0LA0RF_1LD0LD_0RG0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11674_07 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RB_0LA---_0LE1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LB_0RA---_0RE1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11674_08 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RB_0LA0RE_0LF0LG_---1LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LB_0RA0LE_0RF0RG_---1RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11674_09 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RB_0LE---_1RB1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11674_10 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RB_0LE---_1RG1LF_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11674_11 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RF_0LA0RB_0LF0RG_0RD1LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11674_12 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD0LG_1LB0RA_---0RF_0RD1RG_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11674_13 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD0RA_1LB0RE_0LB0LF_---1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RA_1LD0LA_1RB0LE_0RB0RF_---1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11674_14 : ~halts (TM_from_str "1RB1RE_0RC1LA_1RD0RG_1LE1RB_0LF0LE_1RG1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
