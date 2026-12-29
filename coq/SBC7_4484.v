(* SBC7_4484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_00 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE1LD_0RD0RC_1LF1RC_0LB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE1RD_0LD0LC_1RF1LC_0RB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_01 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE1LD_0RE0RD_1LF1RC_0LB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE1RD_0LE0LD_1RF1LC_0RB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_02 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RF0RD_0LB0RE_0RC---_1LD1RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LF0LD_0RB0LE_0LC---_1RD1LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4484_03 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RF0RD_0LB0RE_0RF---_1LD1RC_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LF0LD_0RB0LE_0LF---_1RD1LC_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4484_04 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LB1LD_1RE0LF_1RC0RF_1RG0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RB1RD_1LE0RF_1LC0LF_1LG0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4484_05 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LB1LD_1RE0LF_1RC1RD_0LA0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RB1RD_1LE0RF_1LC1LD_0RA0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4484_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LB1LD_1RE0LF_1RC1RD_0LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RB1RD_1LE0RF_1LC1LD_0RA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4484_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0LB_1RE0RF_1LG0RF_1LF1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0RB_1LE0LF_1RG0LF_1RF1LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4484_08 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0LB_1RE0RF_1LG0RF_1RD1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0RB_1LE0LF_1RG0LF_1LD1LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4484_09 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0LB_1RE0RF_1LG1LF_1LF1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0RB_1LE0LF_1RG1RF_1RF1LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4484_10 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0LB_1RE0RF_1LG1LF_1RD1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0RB_1LE0LF_1RG1RF_1LD1LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_11 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0RD_0LF0RE_0RC---_1RE1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0LD_0RF0LE_0LC---_1LE1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_12 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LE0RD_1LF1RE_0RD0RF_0LB---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RE0LD_1RF1LE_0LD0LF_0RB---_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4484_13 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LG0RD_1LF1RE_0RD0RF_0LB---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RG0LD_1RF1LE_0LD0LF_0RB---_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4484_14 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD1LC_1LE0RE_0RC0LF_1LA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD1RC_1RE0LE_0LC0RF_1RA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
