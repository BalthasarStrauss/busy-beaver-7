(* SBC7_11120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_00 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LA0LD_1LE1RF_1LF0LG_0LB1LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1RA0RD_1RE1LF_1RF0RG_0RB1RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11120_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LA1RD_---1LE_1LF0LF_1LG1RG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1RA1LD_---1RE_1RF0RF_1RG1LG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_02 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LF0LD_1LE---_0LC0LE_1LG1RF_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1RF0RD_1RE---_0RC0RE_1RG1LF_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_11120_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0RD_1RG1RE_1LF1LC_1LA0LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_11120_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0RD_1RG1RE_1LF1LC_1LA0LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11120_05 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LA_0LF0LG_1LB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RA_0RF0RG_1RB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_06 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LA_1LF0LG_1RE---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RA_1RF0RG_1LE---_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0LF0LG_0RB---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0RF0RG_0LB---_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0LF0LG_0RB---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0RF0RG_0LB---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_09 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0LF0LG_0RB---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0RF0RG_0LB---_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11120_10 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0LF0LG_0RB---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0RF0RG_0LB---_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_11 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0LF0LG_0RB---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0RF0RG_0LB---_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_12 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RA0LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LA0RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_13 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RA0LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LA0RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11120_14 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_1LE1LB_0RA0LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LA_1LB0RD_1RE1RB_0LA0RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
