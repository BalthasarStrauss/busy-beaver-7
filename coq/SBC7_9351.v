(* SBC7_9351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RA_0RB0LB_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LA_0LB0RB_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RA_0RB1LB_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LA_0LB1RB_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RA_0RB1LD_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LA_0LB1RD_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_04 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RA_1RB0LB_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LA_1LB0RB_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_05 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RB_1RB1RF_---0LA_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_06 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RB_1RB1RF_---0LA_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RB_1RB1RF_---0LA_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_08 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RB_1RB1RG_---0LA_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_0LA0RE_1RB0LB_---0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1RD1LG_0RA0LE_1LB0RB_---0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9351_10 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RG_1RE---_0LA1LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9351_11 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LB_1LA1RB_0LB---_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RB_1RA1LB_0RB---_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9351_12 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LB_1LA1RB_0LB---_0RA1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RB_1RA1LB_0RB---_0LA1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9351_13 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LB_1LA1RB_0RB---_0LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RB_1RA1LB_0LB---_0RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9351_14 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LF_0LA0RD_1LB0LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RF_0RA0LD_1RB0RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
