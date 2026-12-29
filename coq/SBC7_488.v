(* SBC7_488.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 488) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_488_00 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LF_0LB1LC_1RB1LB_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RF_0RB1RC_1LB1RB_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_488_01 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LF_1LC0RD_1RB1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RF_1RC0LD_1LB1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_488_02 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LF_1LC1LC_1RB1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RF_1RC1RC_1LB1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_488_03 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LF_1RD1LC_1RB1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RF_1LD1RC_1LB1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_04 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0LA1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0RA1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_05 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0LA1RB_0LB0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0RA1LB_0RB0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_06 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0LA1RB_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0RA1LB_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0LB1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0RB1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0LB1RB_0LB0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0RB1LB_0RB0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0RD1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0LD1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_10 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0RD1RB_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0LD1LB_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0RE1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0LE1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_12 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_0RE1RB_0LB0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_0LE1LB_0RB0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_13 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_1LG1LF_0LB0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_1RG1RF_0RB0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_488_14 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_1LE1LF_1LG1RB_0LB0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_1RE1RF_1RG1LB_0RB0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
