(* SBC7_4749.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4749) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4749_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LG_1LC0LF_0LC0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RG_1RC0RF_0RC0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4749_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LG_1LC0LF_0LC0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RG_1RC0RF_0RC0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4749_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LG_1LC0LF_0LC1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RG_1RC0RF_0RC1LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4749_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1LG_1LC0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1RG_1RC0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1RC_1LF0LG_1LB0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1LC_1RF0RG_1RB0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4749_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1RG_1LC0LF_0LC0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1LG_1RC0RF_0RC0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4749_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE1RG_1LC0LF_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LF0RD_1RE1LG_1RC0RF_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB0RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB0LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB0RE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB0LE_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4749_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RG0LD_1LE---_1LF0LC_1LB1RE_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LG0RD_1RE---_1RF0RC_1RB1LE_1RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
