(* SBC7_8603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RC0LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LC0RD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8603_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RC0LD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LC0RD_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RC0LD_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LC0RD_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8603_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RC0LD_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LC0RD_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RG0LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LG0RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF0RG_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF0LG_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8603_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RC1RG_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LC1LG_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8603_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8603_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8603_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RA_0LF1LB_0RG0LD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LA_0RF1RB_0LG0RD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
