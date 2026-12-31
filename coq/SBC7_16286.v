(* SBC7_16286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_00 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_0RE0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_0LE0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_0RE0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_0LE0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_0RF0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_0LF0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_0RF0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_0LF0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16286_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_0RF0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_0LF0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_05 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0LG_1RB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0RG_1LB0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_06 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD0RF_0RG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD0LF_0LG1LF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_07 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LF_0RG---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RF_0LG---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_08 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LG_0RE0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RG_0LE0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_09 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LG_0RF0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RG_0LF0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_10 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LG_0RF0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RG_0LF0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_11 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LG_0RF0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RG_0LF0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_12 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1LG_0RF0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1RG_0LF0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_13 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1RB_0RE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1LB_0LE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16286_14 : ~halts (TM_from_str "1RB1LE_1LC1LF_0LA1RD_0RB0LC_0LD1RB_0RE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_0RA1LD_0LB0RC_0RD1LB_0LE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
