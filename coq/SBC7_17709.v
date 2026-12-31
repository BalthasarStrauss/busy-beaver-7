(* SBC7_17709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17709_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RB0RE_1LG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LB0LE_1RG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17709_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LF_1RF0RA_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RF_1LF0LA_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LG_1LA0RF_1RE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RG_1RA0LF_1LE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA0LG_1RF0RE_1LA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA0RG_1LF0LE_1RA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17709_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LB_1LA1LG_1RB0RF_1RB1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RB_1RA1RG_1LB0LF_1LB1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_1LA0LG_1RB1RF_0LB1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RC_1RA0RG_1LB1LF_0RB1RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LA0LF_1RB0RE_0LA---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RG_1RA0RF_1LB0LE_0RA---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_1LA0LG_0LF0RA_0RA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1LE_1RA0RG_0RF0LA_0LA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17709_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1LE1LB_0LB---_0LA1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RB_1RE1RB_0RB---_0RA1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G B C [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17709_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD---_1LE0RE_0LF0LA_1RE0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD---_1RE0LE_0RF0RA_1LE0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17709_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB0LC_1RB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB0RC_1LB0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17709_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17709_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17709_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_1RG1LB_0RG1RD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_1LG1RB_0LG1LD_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17709_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_1RG1LB_0RG1RD_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_1LG1RB_0LG1LD_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
