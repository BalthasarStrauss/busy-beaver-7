(* SBC7_9714.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9714) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9714_00 : ~halts (TM_from_str "1RB1LF_0LC1LB_1LE0RD_1RE---_0LA1RG_0RB0RE_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_01 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_02 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9714_03 : ~halts (TM_from_str "1RB1LF_0LC1LC_0LA1RD_0RE0LG_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0RA1LD_0LE0RG_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9714_04 : ~halts (TM_from_str "1RB1LF_0LC1LC_0RD1RC_1LE0RE_0LA0RC_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_0LD1LC_1RE0LE_0RA0LC_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_05 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_06 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9714_07 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_08 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_09 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_10 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RG_0LD0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LG_0RD0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_11 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RG_0LD0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LG_0RD0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_12 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RG_0LD0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LG_0RD0LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_13 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RG_0LD0RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LG_0RD0LB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9714_14 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LE1RD_0RC0LE_0LA0RG_0LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RE1LD_0LC0RE_0RA0LG_0RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
