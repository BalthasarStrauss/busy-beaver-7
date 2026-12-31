(* SBC7_19502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LA_1LD0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RA_1RD0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LA_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RA_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LE_1LD0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RE_1RD0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_0LB0LF_1RB1LE_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_0RB0RF_1LB1RE_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19502_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LB_1LA0LG_1RG0RF_---1RB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RB_1RA0RG_1LG0LF_---1LB_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LD_0LB0LF_1RB1LA_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RD_0RB0RF_1LB1RA_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB0LF_0RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB0RF_0LG0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB0LF_0RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB0RF_0LG0LD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB0LF_1RG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB0RF_1LG0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_---0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RA_---0LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_---0RG_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RA_---0LG_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_---0RG_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RA_---0LG_0LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_---0RG_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RA_---0LG_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LA_0LG0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RA_0RG0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19502_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0LB0LC_1RB1LE_---0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0RB0RC_1LB1RE_---0LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
