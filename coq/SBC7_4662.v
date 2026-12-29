(* SBC7_4662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_00 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE---_1RG1LF_0LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE---_1LG1RF_0RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4662_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_0LG1LF_0LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_0RG1RF_0RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4662_02 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LC_1LG1LF_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RC_1RG1RF_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_03 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_0LG1LF_0LA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_0RG1RF_0RA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_04 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1LG1LF_0LA0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1RG1RF_0RA0RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_05 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1LG1LF_0LA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1RG1RF_0RA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_06 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1LG1LF_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1RG1RF_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_07 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1LG1LF_0LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1RG1RF_0RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_08 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4662_09 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LE_1RG1LF_0LA0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RE_1LG1RF_0RA0RD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4662_10 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LF_1LE0LG_1LA1LF_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RF_1RE0RG_1RA1RF_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4662_11 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_1LE0LE_1LF1LC_1LA---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_1RE0RE_1RF1RC_1RA---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4662_12 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_1LE0LE_1LF1LC_1LB---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_1RE0RE_1RF1RC_1RB---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4662_13 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_1LE0LE_1LF1LC_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_1RE0RE_1RF1RC_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4662_14 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1LG_1LE0LE_1LF1LC_1RE---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1RG_1RE0RE_1RF1RC_1LE---_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
