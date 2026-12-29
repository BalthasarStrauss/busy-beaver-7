(* SBC7_3647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3647_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_0LC0LA_1LA1LG_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_0RC0RA_1RA1RG_1RC0LF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3647_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LE1LA_1RB0LD_0LB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RE1RA_1LB0RD_0RB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3647_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LE1LA_1RB0LD_0LB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RE1RA_1LB0RD_0RB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3647_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LE1LA_1RB0LD_0LB1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RE1RA_1LB0RD_0RB1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_3647_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LE1LA_1RB0LD_0LB1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RE1RA_1LB0RD_0RB1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3647_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RE1LD_1RA0LF_1LA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_3647_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_1LF1LE_1LD0RA_0LA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_1RF1RE_1RD0LA_0RA0RD_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3647_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1LF_---0LA_1LA1LG_1RB1RF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1RF_---0RA_1RA1RG_1LB1LF_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3647_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1LF_1LE1LA_1RB0LD_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1RF_1RE1RA_1LB0RD_0LG1LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_3647_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_0LE1RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_0RE1LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3647_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_0LF1RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_0RF1LA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3647_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_1RB1RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_1LB1LA_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3647_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_1RB1RF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_1LB1LF_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3647_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_1RB1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_1LB1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_3647_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LA_1RB0LD_0RG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RA_1LB0RD_0LG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
