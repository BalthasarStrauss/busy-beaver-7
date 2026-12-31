(* SBC7_12082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12082_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1LD_1RC0LE_0LB0RA_1LB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1RD_1LC0RE_0RB0LA_1RB0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12082_01 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RF1RD_1LC1LB_0LD1LG_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LF1LD_1RC1RB_0RD1RG_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12082_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE---_1RF1LF_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE---_1LF1RF_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12082_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0LG_1RF1LF_0LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE0RG_1LF1RF_0RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12082_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE0LG_1RF1LF_0LD0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE0RG_1LF1RF_0RD0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_12082_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE1LB_1RA0LG_0RE0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE1RB_1LA0RG_0LE0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_12082_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE1LB_1RA1RB_0RE0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE1RB_1LA1LB_0LE0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12082_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE1LB_1RF1RD_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE1RB_1LF1LD_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12082_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_---1LD_1LE1LF_0RB0RG_1LG0LE_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_---1RD_1RE1RF_0LB0LG_1RG0RE_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12082_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_0LG0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_0RG0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12082_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12082_11 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12082_12 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12082_13 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12082_14 : ~halts (TM_from_str "1RB1RF_1LC1LF_0LA1LD_1LE---_1RF1LG_1LC0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0RA1RD_1RE---_1LF1RG_1RC0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
