(* SBC7_17894.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17894) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17894_00 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17894_01 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17894_02 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0RA_0LC1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0LA_0RC1LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17894_03 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_1LC0RA_0LC0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_1RC0LA_0RC0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17894_04 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_1LC0RA_0LC0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_1RC0LA_0RC0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17894_05 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_1LF0RA_0LC1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_1RF0LA_0RC1LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17894_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_1LF0RA_0LC1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_1RF0LA_0RC1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17894_07 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LD_1RA0LE_0LF0LB_1LD0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RD_1LA0RE_0RF0RB_1RD0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17894_08 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LD_1RA0LE_0LF0LB_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RD_1LA0RE_0RF0RB_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17894_09 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LD_1RA0LE_0LF0LB_1LD0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RD_1LA0RE_0RF0RB_1RD0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17894_10 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LD_1RA0LE_0LF0LB_1LD1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RD_1LA0RE_0RF0RB_1RD1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17894_11 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE1LB_0LC0LE_0RA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF0RD_1RE1RB_0RC0RE_0LA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17894_12 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE1LB_0LC0LE_0RA0RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF0RD_1RE1RB_0RC0RE_0LA0LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17894_13 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RF0LD_1LE1LB_0LC0LE_0RA0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1LF0RD_1RE1RB_0RC0RE_0LA0LA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17894_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LB0LD_1LE0LF_1RB1LF_1RC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0RB0RD_1RE0RF_1LB1RF_1LC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
