(* SBC7_11049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11049_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_0LF1LD_1RD0LE_1LC1LE_1RC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0RF1RD_1LD0RE_1RC1RE_1LC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11049_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LD1LE_---0LF_0LB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RD1RE_---0RF_0RB0RG_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11049_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LD1LE_1LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RD1RE_1RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11049_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LE---_1LF0LG_1LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RE---_1RF0RG_1RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11049_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LE0LG_1LF---_1LG1LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RE0RG_1RF---_1RG1RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11049_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RD1RC_1LE1LF_1LD---_1LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_0LD1LC_1RE1RF_1RD---_1RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_11049_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1LD_1RC1RD_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1RD_1LC1LD_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11049_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1RD_1RC0RE_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1LD_1LC0LE_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11049_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1RD_1RC1LA_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1LD_1LC1RA_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11049_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LE1RD_1RC1RD_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RE1LD_1LC1LD_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11049_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LF0LD_0RE1RD_0LC0RG_1RE0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11049_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_1LG1RD_1LE0RA_---0LF_0LB0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1RG1LD_1RE0LA_---0RF_0RB0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11049_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_0RE0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_0LE0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11049_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_0RE0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_0LE0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11049_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_0RE0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_0LE0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
