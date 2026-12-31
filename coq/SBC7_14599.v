(* SBC7_14599.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14599) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14599_00 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1LC_0LC0RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1RC_0RC0LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14599_01 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1LC_0LC0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1RC_0RC0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14599_02 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1LG_0RE0LF_1LF1RD_0LC0RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1RG_0LE0RF_1RF1LD_0RC0LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14599_03 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RA_1RE0LE_0LF0RA_1LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;0;1] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14599_04 : ~halts (TM_from_str "1RB0RC_0LA0LA_1RD0LB_1LE0RG_1LC0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RA_1LD0RB_1RE0LG_1RC0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14599_05 : ~halts (TM_from_str "1RB0RC_0LA0LB_0RD1RA_0LE0RG_1LF1RB_1RD0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14599_06 : ~halts (TM_from_str "1RB0RC_0LA0LB_1LD1RC_1LE1LG_1LF0LG_0RC---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RB_1RD1LC_1RE1RG_1RF0RG_0LC---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14599_07 : ~halts (TM_from_str "1RB0RC_0LA0LC_1RD0RE_1LE0RG_1LB0LF_0LE---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RC_1LD0LE_1RE0LG_1RB0RF_0RE---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14599_08 : ~halts (TM_from_str "1RB0RC_0LA0LD_0RD1LG_1LE1RA_0LF0RB_1LC---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14599_09 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD---_0LE0RE_1RF1LG_1RB0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1RD---_0RE0LE_1LF1RG_1LB0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_14599_10 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB0RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_14599_11 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_1RF0LF_0LG1RA_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14599_12 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD1LE_0RE0LF_1LF0LG_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD1RE_0LE0RF_1RF0RG_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14599_13 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD1LE_0RE0LF_1LF0LG_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD1RE_0LE0RF_1RF0RG_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14599_14 : ~halts (TM_from_str "1RB0RC_0LA0LE_0LD---_1RE1LF_0RF0LC_1LG0RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_0RD---_1LE1RF_0LF0RC_1RG0LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
