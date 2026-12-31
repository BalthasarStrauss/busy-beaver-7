(* SBC7_19790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19790_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_01 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_02 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_03 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_0LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_0RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_05 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_06 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LB_1LG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RB_1RG0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_0LA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_0RA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_0RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_0LB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_0RG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_0LG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_1LA0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_1RA0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19790_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_1LB0RA_0LF0LG_1LB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA0RC_1RB0LA_0RF0RG_1RB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
