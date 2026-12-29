(* SBC7_4397.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4397) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4397_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4397_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4397_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD---_0RE0RB_1LA0RC_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4397_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0RB_1LE1RA_---0LF_0LA1LD_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_4397_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RE_0LC0LA_0LF0RA_---1LG_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1LD1LE_0RC0RA_0RF0LA_---1RG_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4397_05 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD0LC_1LE---_0LF1LE_1RA0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4397_06 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD0RG_1LE---_0LF1LE_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4397_07 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD0RG_1RE---_0LF1LE_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4397_08 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4397_09 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4397_10 : ~halts (TM_from_str "1RB0LG_0RC1RG_1RD---_1LE0RC_0LA1RF_1LA0LE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_1LD---_1RE0LC_0RA1LF_1RA0RE_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=1 *)
Lemma sbc7_4397_11 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD0LA_1RE1RF_1RF---_0RG1RE_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4397_12 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4397_13 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD0RD_0LE1RF_1RF1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4397_14 : ~halts (TM_from_str "1RB0LG_1LB0LC_1LD1LE_0RE0LF_1LG1RF_0RD1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1RD1RE_0LE0RF_1RG1LF_0LD1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
