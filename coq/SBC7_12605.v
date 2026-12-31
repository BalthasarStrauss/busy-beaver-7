(* SBC7_12605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12605_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF1LC_0RA0LD_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF1RC_0LA0RD_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12605_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RA0RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LA0LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1LA---_0LF1LE_1RE0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1RA---_0RF1RE_1LE0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0RD_0RB0LE_1RC---_1LA0RA_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_12605_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_0RE1LF_1LA1RC_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RF0RD_0LE1RF_1RA1LC_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_1RE0RE_0RB1RC_1RD---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12605_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12605_08 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RE0LD_1RC1LE_0LA1LF_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LE0RD_1LC1RE_0RA1RF_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0RB0LA_1RB0RF_0LE1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_10 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LE0LD_1RA1LF_0LD0RE_0LA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_0RE0RD_1LA1RF_0RD0LE_0RA1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12605_11 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RF1RD_---0LE_1LA0RC_0RB1RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12605_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0LG1RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0RG1LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12605_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_1RB0RA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_1LB0LA_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12605_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RE0LD_1LA---_0LF1LA_0RE0RA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_1LE0RD_1RA---_0RF1RA_0LE0LA_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
