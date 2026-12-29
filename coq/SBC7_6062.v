(* SBC7_6062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6062_00 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD1LE_0LE---_0LF1RG_1RA1LF_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_01 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_0RE1LE_1LF1RB_1LG1LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_0LE1RE_1RF1LB_1RG1RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=100101 d1a=101 *)
Lemma sbc7_6062_02 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LA_0RD0LC_0LG0LD_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RA_0LD0RC_0RG0RD_0LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_6062_03 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LA_0RD0LC_1LG0LD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RA_0LD0RC_1RG0RD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_6062_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LA_1RB0LC_1LG0LD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RA_1LB0RC_1RG0RD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111110 d1=110110 d1a=11011 *)
Lemma sbc7_6062_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1LF1LE_1RB0LC_1LG0LD_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1RF1RE_1LB0RC_1RG0RD_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1RF1LE_1LF1RB_1LG1LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1LF1RE_1RF1LB_1RG1RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_1RG1LE_1LF1RB_1LG1LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_1LG1RE_1RF1LB_1RG1RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6062_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LC_1RA0LE_1LG1RF_1LC1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6062_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LC_1RA0LE_1RG1RF_1LC---_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6062_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LC_1RA0LE_1RG1RF_1LC---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_0LG1LE_1LF1RB_1LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_0RG1RE_1RF1LB_1RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_0RE1LE_1LF1RB_1LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_0LE1RE_1RF1LB_1RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_0RE1LE_1LF1RB_1LC1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_0LE1RE_1RF1LB_1RC1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6062_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0LF_1LG1LE_1LF1RB_1LC1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0RF_1RG1RE_1RF1LB_1RC1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
