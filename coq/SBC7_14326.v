(* SBC7_14326.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14326) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_00 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LA0RD_1LE0RE_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RA0LD_1RE0LE_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_01 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LA0RD_1LE0RG_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RA0LD_1RE0LG_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_02 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LA0RD_1LE1LA_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RA0LD_1RE1RA_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_03 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LA0RD_1LE1LD_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RA0LD_1RE1RD_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_04 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LA0RD_1LE1RA_0LF0RE_1RA1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RA0LD_1RE1LA_0RF0LE_1LA1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_05 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LD0RC_0RE0LG_1RF0LC_1LA1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RD0LC_0LE0RG_1LF0RC_1RA1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_06 : ~halts (TM_from_str "1RB0LG_0LC1LE_0LD1RC_0LA0RE_1RF0LD_1LA1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0RD1LC_0RA0LE_1LF0RD_1RA1LB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_07 : ~halts (TM_from_str "1RB0LG_0LC1LE_0RE0LD_1LA---_1LD1RF_1LC0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_0LE0RD_1RA---_1RD1LF_1RC0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_08 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE1LD_1LB0RF_0RD---_0LC1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1LE1RD_1RB0LF_0LD---_0RC1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_09 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14326_10 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14326_11 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RF1LD_1LA0RE_0LC0RB_0RD---_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RE_1LF1RD_1RA0LE_0RC0LB_0LD---_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_12 : ~halts (TM_from_str "1RB0LG_0LC1LF_0LA0RD_1RE0LC_1LB1RB_0RA0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0RA0LD_1LE0RC_1RB1LB_0LA0RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_13 : ~halts (TM_from_str "1RB0LG_0LC1LF_0LA0RD_1RE0LC_1LB1RB_0RA0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0RA0LD_1LE0RC_1RB1LB_0LA0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14326_14 : ~halts (TM_from_str "1RB0LG_0LC1LF_0LA0RD_1RE0LC_1LB1RB_0RA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RF_0RA0LD_1LE0RC_1RB1LB_0LA0RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
