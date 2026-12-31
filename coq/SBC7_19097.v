(* SBC7_19097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19097_00 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19097_01 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_0RB0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_0LB0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19097_02 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1LD_0LE0LG_1LA0LC_1LB0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1RD_0RE0RG_1RA0RC_1RB0LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19097_03 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LC1RD_0LA0LE_1LG1LD_1RG---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_1RC1LD_0RA0RE_1RG1RD_1LG---_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [1] [1] [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19097_04 : ~halts (TM_from_str "1RB0RF_0RC1RF_1LD1RE_0LE0RA_1RB0LB_0LG---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19097_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD---_1LE0LB_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19097_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD---_1LE0LD_0LF1LE_1RA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19097_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19097_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD---_1LE0LG_1RB0LF_1LD0RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD---_1RE0RG_1LB0RF_1RD0LE_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19097_09 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19097_10 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19097_11 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RG_1RC1LE_1RA1RF_0RA0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19097_12 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19097_13 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1RE_0LE0RB_1RF1LD_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19097_14 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_0RE0LA_0LA1RC_0RG---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
