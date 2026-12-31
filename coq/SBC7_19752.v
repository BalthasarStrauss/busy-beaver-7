(* SBC7_19752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19752_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RA_1LA0LC_1LF1LE_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LA_1RA0RC_1RF1RE_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19752_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA0LG_0LF---_1LC0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA0RG_0RF---_1RC0LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA1LB_0LF0LG_0RA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA1RB_0RF0RG_0LA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19752_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RD_0LA1LG_0LF0LG_0RA0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LD_0RA1RG_0RF0RG_0LA0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RG_0LA---_0LF1LD_0RA0LD_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LG_0RA---_0RF1RD_0LA0RD_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RG_0RA1LF_0LD---_1LG0LA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LG_0LA1RF_0RD---_1RG0RA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RA_0LA1RE_0LA0RF_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RA_0LA1RE_0RF0RG_---0LB_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RA_0LA1RE_0RF0RG_---1LD_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19752_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RA_0LA1RG_0LA0RF_0RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0RA1LF_0LD---_1LG0LA_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0LA1RF_0RD---_1RG0RA_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0RA1LF_0LD---_1LG0LA_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0LA1RF_0RD---_1RG0RA_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0RA1LF_0LD---_1LG0LA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0LA1RF_0RD---_1RG0RA_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0RA1LF_0LD---_1LG0LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0LA1RF_0RD---_1RG0RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19752_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_0RA1LF_0LD---_1LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_0LA1RF_0RD---_1RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
