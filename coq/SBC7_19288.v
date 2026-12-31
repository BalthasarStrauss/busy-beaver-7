(* SBC7_19288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_00 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1RA_1LD0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1LA_1RD0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19288_01 : ~halts (TM_from_str "1RB1LA_0LC0LF_1RE1LD_1LB0RF_0RD1LA_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1LE1RD_1RB0LF_0LD1RA_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_02 : ~halts (TM_from_str "1RB1LA_0LC0LF_1RG0RD_1RE---_1LA0RF_0LA1LB_1LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1LG0LD_1LE---_1RA0LF_0RA1RB_1RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_03 : ~halts (TM_from_str "1RB1LA_0LC0LF_1RG0RD_1RE1LG_1LA0RF_0LA1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1LG0LD_1LE1RG_1RA0LF_0RA1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19288_04 : ~halts (TM_from_str "1RB1LA_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19288_05 : ~halts (TM_from_str "1RB1LA_0LC0LG_0LF0RD_1RE1LF_1LD0RG_0RA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_0RF0LD_1LE1RF_1RD0LG_0LA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_06 : ~halts (TM_from_str "1RB1LA_0LC0LG_0RE0RD_1LC---_1LD1RF_1LA0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_0LE0LD_1RC---_1RD1LF_1RA0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_07 : ~halts (TM_from_str "1RB1LA_0LC0LG_0RE0RD_1RE---_1LF0RG_1LD1LA_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_0LE0LD_1LE---_1RF0LG_1RD1RA_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19288_08 : ~halts (TM_from_str "1RB1LA_0LC0LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19288_09 : ~halts (TM_from_str "1RB1LA_0LC0LG_1LF0LD_0RE---_1LC0RA_1RE1LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1RF0RD_0LE---_1RC0LA_1LE1RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19288_10 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LF1RD_1LE---_1LG1LC_0LE0LG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_1RF1LD_1RE---_1RG1RC_0RE0RG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19288_11 : ~halts (TM_from_str "1RB1LA_0LC0RA_1RF0LD_0RE0RG_1LB1RC_0RE0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_13 : ~halts (TM_from_str "1RB1LA_0LC0RD_---1RD_1RE1LF_1RF0RG_0LA0RB_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19288_14 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RD0RB_1RE1LF_1RF0RG_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
