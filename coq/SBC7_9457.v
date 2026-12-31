(* SBC7_9457.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9457) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LD_0LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RD_0RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9457_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LD_0LA0RF_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RD_0RA0LF_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LD_0LA1LB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RD_0RA1RB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LD_0LA1RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RD_0RA1LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9457_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LD_0LA1RB_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RD_0RA1LB_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LF_0LA0RD_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RF_0RA0LD_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9457_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LF_0LA0RD_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RF_0RA0LD_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LF_0LA0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RF_0RA0LF_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LF_0LA1LB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RF_0RA1RB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA---_0LB1LF_0LA1RB_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA---_0RB1RF_0RA1LB_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_10 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA0LD_0LB1LB_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA0RD_0RB1RB_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA0LD_0LB1LB_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA0RD_0RB1RB_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA0LD_0LB1LB_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA0RD_0RB1RB_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA0LD_0LB1LD_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA0RD_0RB1RD_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9457_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RF_0LA0LD_0LB1LD_0LA1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LF_0RA0RD_0RB1RD_0RA1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
