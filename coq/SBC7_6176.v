(* SBC7_6176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_03 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6176_07 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RD_0LE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6176_08 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RD_0LE0RA_1RF0LC_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6176_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RD_0LE1LF_1RF0LC_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6176_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RD_0LE1LF_1RF0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6176_11 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD0RD_1RE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_12 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1LF_1LE---_0LF0LD_0RG0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1RF_1RE---_0RF0RD_0LG0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_13 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1LG_1LE---_0LF0LD_1RB0LC_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1RG_1RE---_0RF0RD_1LB0RC_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6176_14 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1LG_1LE---_0LF0LD_1RG0LC_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1RG_1RE---_0RF0RD_1LG0RC_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
