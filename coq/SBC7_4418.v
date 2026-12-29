(* SBC7_4418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4418_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG0LD_1LE0RA_1RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG0RD_1RE0LA_1LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG0LD_1LE0RE_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG0RD_1RE0LE_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4418_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1RD_0RE1RD_0LF---_0RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG1LD_0LE1LD_0RF---_0LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4418_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG1RD_1LE1RD_1LB1LF_1LE0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG1LD_1RE1LD_1RB1RF_1RE0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE0LG_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE0RG_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LA_0RD0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RA_0LD0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LA_1LF0LF_0LC1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RA_1RF0RF_0RC1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LA_1RB0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RA_1LB0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LF_0LF1LC_0RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RF_0RF1RC_0LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LF_0RD1LC_0RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RF_0LD1RC_0LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LF_0RD1LC_1RB---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RF_0LD1RC_1LB---_0LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LF_1LF1LC_0RA---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RF_1RF1RC_0LA---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4418_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_1LE1LF_1LF1LC_1RB---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_1RE1RF_1RF1RC_1LB---_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4418_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD0LC_0LE0RA_1LC1LF_1LD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD0RC_0RE0LA_1RC1RF_1RD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4418_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1RC_1LE---_---1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1LC_1RE---_---1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
