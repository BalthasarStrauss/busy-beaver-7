(* SBC7_512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_00 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_0RF1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_0LF1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_01 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_0RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_0LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_02 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_06 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_07 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_08 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RA1LF_0LG0LA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LA1RF_0RG0RA_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_09 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RG1LF_0LG0LA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LG1RF_0RG0RA_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RB_1RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LB_1LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_11 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RC_1LB1LC_0LA0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LC_1RB1RC_0RA0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_12 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RD_1LB1LC_0LA0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LD_1RB1RC_0RA0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_13 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RD_1LF1LC_1LA0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LD_1RF1RC_1RA0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_512_14 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE1RF_0RF1LC_0LA0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE1LF_0LF1RC_0RA0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
