(* SBC7_14914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LB1RF_0RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LF1RG_1LC---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1RD_0RE0LD_1LF1RG_1LC---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14914_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RF0LD_0LE0RG_1LF0LE_1RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1LF0RD_0RE0LG_1RF0RE_1LD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14914_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LA0LD_1LA0LG_1RB0RF_0LB1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RA0RD_1RA0RG_1LB0LF_0RB1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14914_06 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LA0LD_1LA0LG_1RB0RF_0LB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RA0RD_1RA0RG_1LB0LF_0RB1RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14914_07 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LA0LD_1LA0LG_1RB0RF_0LB1LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RA0RD_1RA0RG_1LB0LF_0RB1RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_08 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RE_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LE_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LF_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14914_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LG0LD_1LA---_0LF1LC_0RA0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RG0RD_1RA---_0RF1RC_0LA0RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14914_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LG0LD_1LA---_0LF1LC_0RA0LD_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RG0RD_1RA---_0RF1RC_0LA0RD_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
