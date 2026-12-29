(* SBC7_3403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3403_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_1RE0RF_0RC1LF_0LA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RA_1LA0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LA_1RA0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RA_1LA0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LA_1RA0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RA_1LA0LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LA_1RA0RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RA_1LA0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LA_1RA0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RA_1LA0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LA_1RA0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RG_1LA0LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LG_1RA0RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RG_1LA0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LG_1RA0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA---_1LF0RG_1LA0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA---_1RF0LG_1RA0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA0RD_1LF---_1LC0LD_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA0RD_1LF---_1LC0LD_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3403_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA0RD_1LF---_1LC0LD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA0LD_1RF---_1RC0RD_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3403_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LA0RD_1RF---_1LF0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1LB_0RA0LD_1LF---_1RF0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3403_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RC_0LA0RF_0RC0LD_---1LA_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3403_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RC_1LA1RA_1RF1LD_1RB0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
