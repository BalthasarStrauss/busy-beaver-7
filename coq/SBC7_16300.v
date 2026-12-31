(* SBC7_16300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16300_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RF_0LF0RE_0LG0RC_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LF_0RF0LE_0RG0LC_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16300_01 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD0RF_0LF0RE_0LG0RC_0LA1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD0LF_0RF0LE_0RG0LC_0RA1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_02 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB0LG_0LA0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB0RG_0RA0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB0LG_0LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB0RG_0RA0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_04 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB0LG_0LA0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB0RG_0RA0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LF_0LG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RF_0RG0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_07 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LF_0LG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RF_0RG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LF_1LG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RF_1RG0LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_10 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LG_0LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RG_0RA0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_11 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LF_0LA0LA_0LB1LG_0LA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RF_0RA0RA_0RB1RG_0RA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16300_12 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LG_0LA0RE_0LB0LF_0RC---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RG_0RA0LE_0RB0RF_0LC---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16300_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1LG_0LA0RE_0LB1LF_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1RG_0RA0LE_0RB1RF_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16300_14 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0LE_1LC1LA_0LB0RF_0LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0RE_1RC1RA_0RB0LF_0RD1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
