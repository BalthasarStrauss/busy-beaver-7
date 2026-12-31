(* SBC7_10633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_00 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_01 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10633_02 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10633_03 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_04 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_05 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10633_06 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_07 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF1RF_1LA1LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF1LF_1RA1RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_08 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LG0RF_0LD0LC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RG0LF_0RD0RC_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10633_09 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LG0RF_0LD0LF_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RG0LF_0RD0RF_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10633_10 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_1RF0RB_1LA1LG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_1LF0LB_1RA1RG_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111101 d1a=1111 *)
Lemma sbc7_10633_11 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RF_1LE---_1LF0LB_1RG0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LF_1RE---_1RF0RB_1LG0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111101 d1a=1111 *)
Lemma sbc7_10633_12 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RF_1LE---_1LF0LB_1RG0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LF_1RE---_1RF0RB_1LG0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111011 d1a=111 *)
Lemma sbc7_10633_13 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RF_1LE---_1LF1LD_1RG0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LF_1RE---_1RF1RD_1LG0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10633_14 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD1RF_0LE0RB_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
