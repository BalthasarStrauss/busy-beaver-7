(* SBC7_4674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_00 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RA0LF_0RA0LB_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LA0RF_0LA0RB_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_01 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RA0LF_0RA0LB_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LA0RF_0LA0RB_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_02 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RA0LF_0RA0LB_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LA0RF_0LA0RB_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_03 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RA0LF_0RA0LB_1LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LA0RF_0LA0RB_1RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_04 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_05 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_06 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_07 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_08 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_09 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LB_1LC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RB_1RC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_10 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RE_1RB0LF_0RA0LG_1LC1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LE_1LB0RF_0LA0RG_1RC1RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4674_11 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD1RF_1RE0LG_---0LC_0RA0LE_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD1LF_1LE0RG_---0RC_0LA0RE_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4674_12 : ~halts (TM_from_str "1RB0RA_1LB0RC_0RD1LA_1RE0LE_0LF1RG_1LD1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_4674_13 : ~halts (TM_from_str "1RB0RA_1LB0RC_0RG1LD_0LE---_1LF1LC_1LC0LA_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4674_14 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD1RG_1LE---_1LF0RF_1RG0LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RB1RC_0RD1LG_1RE---_1RF0LF_1LG0RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
