(* SBC7_19912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19912_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA0RF_0RA1RG_0LC0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA0LF_0LA1LG_0RC0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19912_01 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA0RG_0RA1RG_0LC0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA0LG_0LA1LG_0RC0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19912_02 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA0RG_0RA1RG_0LE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA0LG_0LA1LG_0RE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19912_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA1LG_0RA0RA_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA1RG_0LA0LA_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19912_04 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA1LG_0RA0RF_0LE0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA1RG_0LA0LF_0RE0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19912_05 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_1LA1RE_0RA1RG_0LE0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LE0RD_1RA1LE_0LA1LG_0RE0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_0RA0RA_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_0LA0LA_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_07 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_0RA0RA_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_0LA0LA_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_0RA0RF_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_0LA0LF_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_0RA0RF_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_0LA0LF_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_1LB0RA_0LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_1RB0LA_0RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_19912_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LC_1LB0RA_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RC_1RB0LA_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19912_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LG_0RA0RA_0LE0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RG_0LA0LA_0RE0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19912_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0LG_0RA0RF_0LE0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0RG_0LA0LF_0RE0RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19912_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA0RB_0RA0RG_0LC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_1LF0RD_1RA0LB_0LA0LG_0RC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
