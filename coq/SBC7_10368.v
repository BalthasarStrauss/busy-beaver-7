(* SBC7_10368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10368_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_0LE1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_0RE1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_0LE1LB_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_0RE1RB_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10368_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_0LE1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_0RE1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC0LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC0RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10368_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LB_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RB_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA---_1RF1RB_1LC1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA---_1LF1LB_1RC1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10368_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1LF1RB_0RG---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1RF1LB_0LG---_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10368_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10368_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_1LA0RE_1RC0LF_0RA---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_1RA0LE_1LC0RF_0LA---_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
