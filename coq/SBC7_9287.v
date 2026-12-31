(* SBC7_9287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9287_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1LG_0LA0RG_0LF0RB_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1RG_0RA0LG_0RF0LB_0LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9287_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1LG_0LA0RG_0LF1LA_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1RG_0RA0LG_0RF1RA_0LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9287_02 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RA_1LB1LF_---0RF_1LG0LA_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LA_1RB1RF_---0LF_1RG0RA_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9287_03 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA---_0LF0RB_0RC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA---_0RF0LB_0LC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RA_0LF1LG_0RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LA_0RF1RG_0LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_05 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RA_0LF1LG_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LA_0RF1RG_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_06 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RA_0LF1LG_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LA_0RF1RG_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_07 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RA_0LF1LG_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LA_0RF1RG_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9287_08 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RB_0LA1RB_0RD0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9287_09 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RB_0LA1RB_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_10 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RG_0LF0RB_0RC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LG_0RF0LB_0LC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RG_0LF0RB_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LG_0RF0LB_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_12 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RG_0LF0RB_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LG_0RF0LB_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_13 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RG_0LF0RB_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LG_0RF0LB_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9287_14 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RF_0LA0RG_0LF0RB_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LF_0RA0LG_0RF0LB_0LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
