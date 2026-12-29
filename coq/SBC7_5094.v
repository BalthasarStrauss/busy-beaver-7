(* SBC7_5094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5094_00 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RC_0RE0LG_1LF0RC_1LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LC_0LE0RG_1RF0LC_1RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5094_01 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RC_1LE0RA_1LF0LF_1LG---_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LC_1RE0LA_1RF0RF_1RG---_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_02 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RG_1LE0RA_1LF0LD_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LG_1RE0LA_1RF0RD_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5094_03 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LD_0RE0LG_1LF0RC_1LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RD_0LE0RG_1RF0LC_1RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5094_04 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_1LA0RG_0LF1LC_1LA---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_1RA0LG_0RF1RC_1RA---_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_5094_05 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_1LC0RG_0LF1LC_1LA---_0RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_1RC0LG_0RF1RC_1RA---_0LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_06 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LE_1LE0RA_1LG0LF_1LE---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RE_1RE0LA_1RG0RF_1RE---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_07 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_1LE0RA_1LF0LD_1LC0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_1RE0LA_1RF0RD_1RC0RC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_08 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_1LE0RA_1RD0LF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_1RE0LA_1LD0RF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_09 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_1LE0RA_1RD0LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_1RE0LA_1LD0RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5094_10 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1LG_1LE0RA_1RF0LF_1LG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1RG_1RE0LA_1LF0RF_1RG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5094_11 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RB_0RE0LG_1LF0RC_1LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LB_0LE0RG_1RF0LC_1RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5094_12 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RB_1LE0RA_1LF0LF_1LG---_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LB_1RE0LA_1RF0RF_1RG---_1RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5094_13 : ~halts (TM_from_str "1RB0RC_0LA0LF_0RD0LD_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5094_14 : ~halts (TM_from_str "1RB0RC_0LA0LF_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
