(* SBC7_5761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5761_00 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF0LD_0LE---_1RC1LB_1LD1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LF0RD_0RE---_1LC1RB_1RD1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5761_01 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF0LD_0LE1LG_1RC1LB_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LF0RD_0RE1RG_1LC1RB_1RD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5761_02 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RF0LD_0LE1RG_1RC1LB_1LD1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LF0RD_0RE1LG_1LC1RB_1RD1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5761_03 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5761_04 : ~halts (TM_from_str "1RB0RE_0LC1LD_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5761_05 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD0LC_1RA0LE_1LC1RF_0LF0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD0RC_1LA0RE_1RC1LF_0RF0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5761_06 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0LE0LA_0LF0RG_0RG---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_0RE0RA_0RF0LG_0LG---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5761_07 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0LE0LA_0LF0RG_1RD---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_0RE0RA_0RF0LG_1LD---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_5761_08 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0LE0LG_1RF0RD_1RA---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_0RE0RG_1LF0LD_1LA---_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_5761_09 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_0RE0LA_1RF1RA_0RC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5761_10 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_1RA0LF_1RD0RF_0LG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_1LA0RF_1LD0LF_0RG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_5761_11 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_1RA0LF_1RG0RF_0LE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_1LA0RF_1LG0LF_0RE0RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5761_12 : ~halts (TM_from_str "1RB0RE_0LC1LE_0LD0LB_1LA0RC_1LB1RF_1RG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0RD0RB_1RA0LC_1RB1LF_1LG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5761_13 : ~halts (TM_from_str "1RB0RE_0LC1LE_0LD0LB_1LA1LA_1LB1RF_1RG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0RD0RB_1RA1RA_1RB1LF_1LG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5761_14 : ~halts (TM_from_str "1RB0RE_0LC1LE_0LD0LB_1LA1LE_1LB1RF_1RG0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0RD0RB_1RA1RE_1RB1LF_1LG0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
