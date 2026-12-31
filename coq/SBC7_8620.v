(* SBC7_8620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0LB_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0RB_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0LB_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0RB_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0LB_0RC0LD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0RB_0LC0RD_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0LB_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0RB_0LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0RG_0RC0LD_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0LG_0LC0RD_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF0RG_0RC0LD_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF0LG_0LC0RD_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LB_0RC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RB_0LC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LB_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RB_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LB_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RB_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8620_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LB_0RC0LD_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RB_0LC0RD_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LB_0RC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RB_0LC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LD_0RC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RD_0LC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LD_0RC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RD_0LC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LD_0RC0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RD_0LC0RD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8620_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0RG_0LF1LD_0RC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0LG_0RF1RD_0LC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
