(* SBC7_2805.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2805) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2805_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0RA_1LE---_1RF1LF_0LA0RG_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0LA_1RE---_1LF1RF_0RA0LG_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2805_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0RA_1LE---_1RF1LF_0LA0RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0LA_1RE---_1LF1RF_0RA0LG_0LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2805_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0RD_0LE0RD_1RF1LG_0RC0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0LD_0RE0LD_1LF1RG_0LC0RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2805_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD0RD_0LG1LE_0RB---_0RC0LA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD0LD_0RG1RE_0LB---_0LC0RA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2805_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1LB_1LE1LE_1LA0LG_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1RB_1RE1RE_1RA0RG_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2805_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RC_1RE1LA_1LF0RG_0LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LC_1LE1RA_1RF0LG_0RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_2805_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RA0LD_0LE1LC_1LA0RF_1RG---_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2805_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RA1LC_0LC0RE_1LD---_0RB0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2805_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RA1LD_1LE0RA_1LA1LG_---0RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LA1RD_1RE0LA_1RA1RG_---0LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111100 d1a=1111 *)
Lemma sbc7_2805_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE0LC_1LA0RG_0RC0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2805_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE0LG_1LB1LD_1RA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB0LA_1RE0RG_1RB1RD_1LA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2805_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE0LG_1LB1LD_1RA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB0LA_1RE0RG_1RB1RD_1LA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2805_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE1LG_1LB1LD_1RA0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB0LA_1RE1RG_1RB1RD_1LA0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2805_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE1LG_1LB1LD_1RA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB0LA_1RE1RG_1RB1RD_1LA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2805_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RB0RA_1LE1LG_1LB1LD_1RA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1LB0LA_1RE1RG_1RB1RD_1LA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
