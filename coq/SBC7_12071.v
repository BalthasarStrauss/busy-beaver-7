(* SBC7_12071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0LG_---0RA_1LF1RD_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0RG_---0LA_1RF1LD_0LD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0LD0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0RD0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0LD0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0RD0LG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_03 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0LD1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0RD1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_04 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0LD1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0RD1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12071_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0RG0LB_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0LG0RB_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12071_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_0RG1LD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_0LG1RD_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_07 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1LF0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1RF0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_08 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1LF0RG_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1RF0LG_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_09 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1LF1RG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1RF1LG_1RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12071_10 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1RG0LB_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1LG0RB_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12071_11 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RC_---0RA_1RG1LD_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LC_---0LA_1LG1RD_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RG_---0RA_0LD1RD_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LG_---0LA_0RD1LD_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12071_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RG_---0RA_0LD1RD_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LG_---0LA_0RD1LD_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12071_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE0LD_1LB0RG_---0RA_0RG0LB_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE0RD_1RB0LG_---0LA_0LG0RB_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
