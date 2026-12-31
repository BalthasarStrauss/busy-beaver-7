(* SBC7_19904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_0RA0RF_0LE0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_0LA0LF_0RE0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0LD_1LB0RA_0LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0RD_1RB0LA_0RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1LA0RC_0RA0RF_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1RA0LC_0LA0LF_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19904_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_0RA0RF_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_0LA0LF_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19904_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_0RA0RF_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_0LA0LF_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19904_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_1LB0RA_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_1RB0LA_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19904_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LC_1LB0RA_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RC_1RB0LA_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RA0RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RD_0LA0LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19904_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LD_0RA0RF_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RD_0LA0LF_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19904_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LG_0RA0RA_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RG_0LA0LA_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19904_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RA0LD_1LA0LG_0RA0RA_0LE0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0LA0RD_1RA0RG_0LA0LA_0RE0RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
