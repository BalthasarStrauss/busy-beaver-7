(* SBC7_19762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_00 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LG1RD_0RB0LA_0RF---_0RC0LC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RE_0RG1LD_0LB0RA_0LF---_0LC0RC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_01 : ~halts (TM_from_str "1RB1LE_1LC0LE_0RA0LD_1RA0LA_0LD0RF_1RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_02 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RA0LD_1RA0LA_0LD0RF_1RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19762_03 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RA1LD_0LC1RF_0RD1RB_0RG0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_04 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RB0RD_---1LE_0LF0RG_1RA0LA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_05 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19762_06 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_07 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19762_08 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1LB_0RA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1RB_0LA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_09 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1LB_0RA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1RB_0LA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_10 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1LG_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1RG_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_11 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1LG_0RA0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1RG_0LA0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_12 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1LG_0RA0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1RG_0LA0LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_13 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LE0LD_0RE1LB_1RD0LG_1RA0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RE0RD_0LE1RB_1LD0RG_1LA0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19762_14 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RA0LD_1LE0RG_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0LA0RD_1RE0LG_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
