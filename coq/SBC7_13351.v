(* SBC7_13351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_00 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_0LA0RB_0RC0RF_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_01 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_0LA0RC_0RC0RF_1RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_02 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RB0LA_0RA0RF_1RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_03 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RF0RB_0LA0RD_1RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_04 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LE_1RF0RB_0LF0RD_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LG_0LA0RB_0LF---_0RD1RD_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_13351_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD1LE_0LA0RB_0LA0RF_---1RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_1LA1LF_0LG0LC_0LB0RF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_1RA1RF_0RG0RC_0RB0LF_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_1LA1LF_0LG0LC_0LB0RF_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_1RA1RF_0RG0RC_0RB0LF_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LF_1LA1LG_0LC1LF_0LB---_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RF_1RA1RG_0RC1RF_0RB---_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC0LF_0RC---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC0RF_0LC---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13351_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_1LC---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_1RC---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA0LG_0LC1LF_1RD---_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA0RG_0RC1RF_1LD---_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13351_14 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0LG_1LA1LE_0LC0RF_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD0RG_1RA1RE_0RC0LF_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
