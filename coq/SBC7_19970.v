(* SBC7_19970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE0LD_0RB1LE_0LF0LC_1LG1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE0RD_0LB1RE_0RF0RC_1RG1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1LD_1LE0RE_0LF0LC_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1RD_1RE0LE_0RF0RC_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LF1LD_1LE0LG_0LB0LD_0RB---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RF1RD_1RE0RG_0RB0RD_0LB---_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LF1LD_1LE1LG_0LB0LD_0RB---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RF1RD_1RE1RG_0RB0RD_0LB---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LG1LD_1LE1LF_0RD0LD_0LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1RG1RD_1RE1RF_0LD0RD_0RB0LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19970_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RE0RD_0LD1LB_1RG1RF_0RC0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19970_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF0LD_1LE---_1RB1LC_0LB0LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF0RD_1RE---_1LB1RC_0RB0RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19970_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF0LD_1LE1LG_1LC0LF_0LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF0RD_1RE1RG_1RC0RF_0RC0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF1LD_1LE0LG_0LB0LD_---0RA_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF1RD_1RE0RG_0RB0RD_---0LA_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF1LD_1LE1LF_0LB0LD_---0RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF1RD_1RE1RF_0RB0RD_---0LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19970_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RF1LD_1LE1RF_0LC0LD_0LA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LF1RD_1RE1LF_0RC0RD_0RA---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19970_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_1LF0LF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_1RF0RF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19970_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RA1LD_0LE1LF_1RF0LG_1RA---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0LA1RD_0RE1RF_1LF0RG_1LA---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
