(* SBC7_5695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5695_00 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB0RF_0LG0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB0LF_0RG0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5695_01 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5695_02 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1LA_1LE1RC_0LB1RF_0LB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1RA_1RE1LC_0RB1LF_0RB0RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5695_03 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1RF_1LE1RC_0LB0LG_0LF1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1LF_1RE1LC_0RB0RG_0RF1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5695_04 : ~halts (TM_from_str "1RB0RD_1RC1LD_0RD1RG_1LE0LF_0LB0LE_0RB---_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_0LD1LG_1RE0RF_0RB0RE_0LB---_0RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5695_05 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LA1RG_0RC0LE_1LF---_0LA1LA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_06 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_0RG0RA_1LC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_0LG0LA_1RC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_07 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_0RG0RA_1LC1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_0LG0LA_1RC1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_08 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_1RC0RA_1LC1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_1LC0LA_1RC1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_09 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_1RC0RA_1LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_1LC0LA_1RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_10 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_1RG0RA_1LC1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_1LG0LA_1RC1RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5695_11 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_1RG0RA_1LC1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_1LG0LA_1RC1RA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=100111 d1a=- *)
Lemma sbc7_5695_12 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0RF_1RF1LE_0LC1LB_1RG0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0LF_1LF1RE_0RC1RB_1LG0RB_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_5695_13 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LD0LG_1RA0LE_0LC1LF_0RA0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RD0RG_1LA0RE_0RC1RF_0LA0RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5695_14 : ~halts (TM_from_str "1RB0RD_1RC1LD_1RD1LF_0RE0RA_1RF1RA_0LC0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
