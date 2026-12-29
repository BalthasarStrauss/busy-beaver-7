(* SBC7_3280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_00 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LB_1LD---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RB_1RD---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_01 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LB_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RB_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_02 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_0RE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_0LE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_0RE---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_0LE---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_04 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_0RE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_0LE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_05 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_0RE---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_0LE---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_06 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_0RE---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_0LE---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_07 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_1LD---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_1RD---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_09 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_10 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_1LD---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_1RD---_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LC_1LD---_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RC_1RD---_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_12 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LF_1LD---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RF_1RD---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_13 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LC_1LF1LF_1LD---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RC_1RF1RF_1RD---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3280_14 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RG_0LA0LF_1LF0RA_1LD---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LG_0RA0RF_1RF0LA_1RD---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
