(* SBC7_11888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11888_00 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---0RA_0RA0LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---0LA_0LA0RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11888_01 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LC_1RE1LB_---0RA_0RA0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RC_1LE1RB_---0LA_0LA0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1LB_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1RB_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1LB_---0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1RB_---0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1RC_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1LC_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1RC_---0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1LC_---0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1RC_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1LC_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11888_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11888_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB0LD_1LE1LB_0RA1LB_0RG0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB0RD_1RE1RB_0LA1RB_0LG0LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_11888_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB0LD_1LE1LB_0RA1LB_0RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB0RD_1RE1RB_0LA1RB_0LG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1LB_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1RB_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1LB_---0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1RB_---0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1LB_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1RB_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1RC_---0RG_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1LC_---0LG_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11888_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RB1LD_1LE1LB_0RA1RC_---0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LB1RD_1RE1RB_0LA1LC_---0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
