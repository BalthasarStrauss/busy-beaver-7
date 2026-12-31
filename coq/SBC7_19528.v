(* SBC7_19528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19528_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RE0LD_1LA---_1RF0LD_1RG0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_01 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LF_0LG0LE_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RF_0RG0RE_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_02 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB0LE_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB0RE_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA---_0LC1LG_1RB1RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA---_0RC1RG_1LB1LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA0LF_1RB0LF_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA0RF_1LB0RF_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA0LF_1RB1LA_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA0RF_1LB1RA_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA0LF_1RB1LE_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA0RF_1LB1RE_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA0LG_0LC0LF_1RB0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA0RG_0RC0RF_1LB0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA1LE_1RB0LF_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA1RE_1LB0RF_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RF0LD_1LA1LE_1RB1LF_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LF0RD_1RA1RE_1LB1RF_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19528_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RG0LD_1LA---_0LF1LG_0RA0LD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LG0RD_1RA---_0RF1RG_0LA0RD_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19528_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LD0LB_0LE0LF_1RD0RA_0LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_1RD0RB_0RE0RF_1LD0LA_0RG0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
