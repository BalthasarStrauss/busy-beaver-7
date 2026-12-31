(* SBC7_16408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_00 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LG1LA_0LA0RE_1RA---_0LB1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0RG1RA_0RA0LE_1LA---_0RB1LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_01 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LG1LA_0LA0RE_1RA---_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0RG1RA_0RA0LE_1LA---_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_02 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LG1LA_0LA0RE_1RA---_0LB1RF_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0RG1RA_0RA0LE_1LA---_0RB1LF_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_16408_03 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA---_0LB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA---_0RB1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B A [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_04 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA---_0LB1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA---_0RB1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_05 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA0LA_0LB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA0RA_0RB1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_06 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA0LC_0LB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA0RC_0RB1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_07 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA0LD_0LB1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA0RD_0RB1LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_08 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA0LG_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA0RG_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_09 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA0RC_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA0LC_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_10 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1LA_0LB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1RA_0RB1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_16408_11 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1LA_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1RA_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B A [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_12 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1LE_0LB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1RE_0RB1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_13 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1RA_0LB1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1LA_0RB1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16408_14 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LG1LA_0LA0RE_1RA1RA_0LB1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_1RG1RA_0RA0LE_1LA1LA_0RB1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat A F D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
