(* SBC7_539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_539_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_0RB1LF_0LD0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_0LB1RF_0RD0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_0RB1LF_0LD0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_0LB1RF_0RD0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_0RD1LF_0LD0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_0LD1RF_0RD0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_539_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_539_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_539_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1LA1LF_0LD0LG_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1RA1RF_0RD0RG_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RB1LF_0LD0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LB1RF_0RD0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RB1LF_0LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LB1RF_0RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RB1LF_0LD0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LB1RF_0RD0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RB1LF_0LD0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LB1RF_0RD0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RD1LF_0LD0LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LD1RF_0RD0RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_539_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0RA_1RD1LF_0LD0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0LA_1LD1RF_0RD0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
