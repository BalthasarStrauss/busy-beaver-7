(* SBC7_7268.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7268) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE0RD_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_04 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RB_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RB_1RC1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LB_1LC1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7268_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_0RG1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_0LG1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_0RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_0LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_13 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7268_14 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
