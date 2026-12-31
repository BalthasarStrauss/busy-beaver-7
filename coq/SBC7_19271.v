(* SBC7_19271.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19271) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19271_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB0RF_0RF0LE_0RB0LD_1LC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19271_01 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_0LE1LD_0RF1RA_0LA---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19271_02 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_0LE1LD_1RF1RA_1RC---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19271_03 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LB0LE_0RF1RD_1RA0RF_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19271_04 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD0RE_0LA1LB_1RA0RF_1LC---_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19271_05 : ~halts (TM_from_str "1RB0RG_1RC0LE_0LD1RA_---0LE_0LF1LE_1RB1RA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_19271_06 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD---_1RE1LF_0RF0LB_1LG0RA_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD---_1LE1RF_0LF0RB_1RG0LA_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19271_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RF_0LE---_1LB1LE_1RG1RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_08 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_10 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_11 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_12 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_1RB0LF_0LD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_1LB0RF_0RD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_13 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_1RB0LF_1RG0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_1LB0RF_1LG0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19271_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RA_1LB0LD_1RG0LF_0LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LA_1RB0RD_1LG0RF_0RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
