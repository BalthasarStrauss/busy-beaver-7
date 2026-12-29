(* SBC7_5120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5120_00 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LD0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RD0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5120_01 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LG0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RG0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5120_02 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LG0RB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RG0LB_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5120_03 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_0LG0RB_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_0RG0LB_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5120_04 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD---_1LE1RA_1LB0LE_1RB0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD---_1RE1LA_1RB0RE_1LB0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_5120_05 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0LA_1LE0RA_1LB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0RA_1RE0LA_1RB0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5120_06 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0LA_1LE0RA_1LB1LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0RA_1RE0LA_1RB1RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5120_07 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0LA_1LE0RA_1LB1LD_1LG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0RA_1RE0LA_1RB1RD_1RG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5120_08 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0RF_1LE0RA_1LB0LD_0LD0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0LF_1RE0LA_1RB0RD_0RD0LG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5120_09 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0RF_1LE0RA_1LB0LD_0LD1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0LF_1RE0LA_1RB0RD_0RD1LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5120_10 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0RF_1LE0RA_1LB0RB_0LD0RG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0LF_1RE0LA_1RB0LB_0RD0LG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5120_11 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD0RF_1LE0RA_1LB0RB_0LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD0LF_1RE0LA_1RB0LB_0RD1LG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=101111 d1a=101 *)
Lemma sbc7_5120_12 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1RD_1LE0RA_1LB0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1LD_1RE0LA_1RB0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5120_13 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1RD_1LE0RA_1LB1LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1LD_1RE0LA_1RB1RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5120_14 : ~halts (TM_from_str "1RB0RC_0LA1LF_1RD1RD_1LE0RA_1LB1LD_1LG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RF_1LD1LD_1RE0LA_1RB1RD_1RG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
