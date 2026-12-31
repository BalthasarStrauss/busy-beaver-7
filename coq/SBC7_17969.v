(* SBC7_17969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17969_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RD_0LE1RB_0RG1LF_0LB1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LD_0RE1LB_0LG1RF_0RB1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_01 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD0RG_0LE---_0RG1LF_0LB1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD0LG_0RE---_0LG1RF_0RB1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_02 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_03 : ~halts (TM_from_str "1RB0LD_1LB0RC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_17969_04 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RG0LD_1LE---_1LF0LC_1LA1LG_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1LG0RD_1RE---_1RF0RC_1RA1RG_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1;0;0] [1] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_05 : ~halts (TM_from_str "1RB0LD_1LB1LC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1RC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_06 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE0LG_1RC1LF_1LD0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1LC_0LF0RA_0RE0RG_1LC1RF_1RD0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_07 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LG_1RC1LF_1LD0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1LC_0LF0RA_0RE1RG_1LC1RF_1RD0LD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_08 : ~halts (TM_from_str "1RB0LD_1LB1RC_1LD0RD_0LE0LG_1RF1LC_0RC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB1LC_1RD0LD_0RE0RG_1LF1RC_0LC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17969_09 : ~halts (TM_from_str "1RB0LD_1LC---_0LE0RA_0RB1RD_1RF0LA_0RG0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_10 : ~halts (TM_from_str "1RB0LD_1LC---_1LD1RC_1LF1RE_0RC1LA_1RD0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1RD1LC_1RF1LE_0LC1RA_1LD0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_11 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RE0LD_1LB0RG_0LA1LF_1RD---_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_0LE0RD_1RB0LG_0RA1RF_1LD---_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_12 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RE0LD_1LB0RG_0LA1LF_1RD---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RE_0LE0RD_1RB0LG_0RA1RF_1LD---_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17969_13 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RD0LD_1LB0RE_0RF0RE_0LA1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RF_1LD0RD_1RB0LE_0LF0LE_0RA1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17969_14 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RC_0LF0RE_0RC0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LC_0RF0LE_0LC0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
