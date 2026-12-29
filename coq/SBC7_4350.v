(* SBC7_4350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_4350_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD1LF_1LE1RB_1LA1LC_0LG---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_0LD1RF_1RE1LB_1RA1RC_0RG---_1RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4350_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LB0LD_1RE---_0RF0LG_1LG0RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RB0RD_1LE---_0LF0RG_1RG0LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LC_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RC_0LG1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_07 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_08 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_09 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_10 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_11 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_12 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB0RF_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB0LF_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB1RB_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4350_14 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LE---_0LA0LD_1RB1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1RD0LF_1RE---_0RA0RD_1LB1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
