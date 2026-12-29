(* SBC7_4048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LC_1RG1RA_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RC_1LG1LA_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LC_1RG1RA_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RC_1LG1LA_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LG_1RC1RA_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RG_1LC1LA_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LG_1RC1RA_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RG_1LC1LA_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LG_1RG1RA_0LC0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RG_1LG1LA_0RC0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_4048_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA1LG_1RG1RA_0LG0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RA1RG_1LG1LA_0RG0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LE1LE_0RA0LD_0LG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RE1RE_0LA0RD_0RG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LE1LE_0RA0LD_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RE1RE_0LA0RD_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LF1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RF1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_0LF1LE_0RA0LD_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_0RF1RE_0LA0RD_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4048_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA0LC_0LG0RF_1LC1RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA0RC_0RG0LF_1RC1LE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4048_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LA1LD_0RA1RB_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RA1RD_0LA1LB_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4048_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1RC_1LE1LE_0RA0LD_0LG---_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1LC_1RE1RE_0LA0RD_0RG---_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
