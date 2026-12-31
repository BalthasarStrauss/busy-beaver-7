(* SBC7_10635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10635_00 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10635_01 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RA_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LA_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10635_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10635_03 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10635_04 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB1RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10635_05 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10635_06 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RE_1RG1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LE_1LG1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_07 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_08 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0LG_1RB1LF_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_09 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0RD_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0LD_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_10 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_11 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_12 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE0RG_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE0LG_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10635_13 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE1LB_1RG1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE1RB_1LG1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10635_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
