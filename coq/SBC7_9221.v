(* SBC7_9221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1RF_0LF0LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1LF_0RF0RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1RF_0LF1LG_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1LF_0RF1RG_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1RG_0LF1LD_0RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1LG_0RF1RD_0LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1RG_0LF1LD_0RG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1LG_0RF1RD_0LG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_0LA1RG_0LF1LF_0RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_0RA1LG_0RF1RF_0LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9221_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_1LA1RB_1LF0RD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_1RA1LB_1RF0LD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9221_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_1LA1RB_1LF1LB_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_1RA1LB_1RF1RB_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9221_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_1LA1RB_1LF1LG_0LA0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_1RA1LB_1RF1RG_0RA0RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9221_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_1LA1RB_1LF1LG_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_1RA1LB_1RF1RG_0RA0RF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9221_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RD_1LA1RB_1LF1LG_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LD_1RA1LB_1RF1RG_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9221_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RE_0LE---_1LF1RB_0LG0RE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LE_0RE---_1RF1LB_0RG0LE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9221_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RE_0LE---_1LF1RB_0LG1LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LE_0RE---_1RF1LB_0RG1RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9221_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_0LA0LG_1LF0RB_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LF_0RA0RG_1RF0LB_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9221_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_0LA0RD_1LD1RG_0RD1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_9221_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RF_0LA0RD_1LD1RG_1RB1RA_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
