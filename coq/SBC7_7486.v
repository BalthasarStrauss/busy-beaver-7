(* SBC7_7486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7486_00 : ~halts (TM_from_str "1RB1LC_0RC0LC_0RD1LG_1RE1RB_1LF0LA_1RD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_0LD1RG_1LE1LB_1RF0RA_1LD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7486_01 : ~halts (TM_from_str "1RB1LC_0RC0LC_0RD1LG_1RE1RB_1LF0LA_1RE0LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_0LD1RG_1LE1LB_1RF0RA_1LE0RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7486_02 : ~halts (TM_from_str "1RB1LC_0RC0LC_0RD1LG_1RE1RB_1LF0LA_1RE0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_0LD1RG_1LE1LB_1RF0RA_1LE0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7486_03 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RE_0LA1RF_0LA0RF_1LA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LE_0RA1LF_0RA0LF_1RA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7486_04 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RE_0LA1RG_0LA0RF_1LA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LE_0RA1LG_0RA0LF_1RA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_7486_05 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_1LE---_0LA0LD_0RG1RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_1RE---_0RA0RD_0LG1LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_7486_06 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RF_1LE---_0LA0LD_1RG1RB_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LF_1RE---_0RA0RD_1LG1LB_0LC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7486_07 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE0LE_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0RE0RE_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7486_08 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE1LA_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0RE1RA_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7486_09 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE1LG_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0RE1RG_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_7486_10 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE1RB_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0RE1LB_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7486_11 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0RG_0LE1RG_1LF0LE_0LA---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0LG_0RE1LG_1RF0RE_0RA---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_7486_12 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD1RG_0LE0RD_1LA0LF_0LE---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD1LG_0RE0LD_1RA0RF_0RE---_0LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7486_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7486_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_0LD0RE_1RE1LG_0RF---_1LC1RB_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
