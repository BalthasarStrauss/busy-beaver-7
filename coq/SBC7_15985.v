(* SBC7_15985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RF1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LF1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RF1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LF1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_0LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15985_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15985_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_0RG---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_0LG---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_1LG---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_1RG---_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15985_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1LA_0LA0RA_0LB1LF_1LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1RA_0RA0LA_0RB1RF_1RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
