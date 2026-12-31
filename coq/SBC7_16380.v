(* SBC7_16380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_00 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_01 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB0LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_02 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB0LE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_03 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_04 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_05 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_06 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_07 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1LG_0LB1RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1RG_0RB1LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_08 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1RB_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1LB_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_09 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1RB_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1LB_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_10 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1RG_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1LG_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_11 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RE_0RD1LE_0LA1RG_0LB1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LE_0LD1RE_0RA1LG_0RB1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16380_12 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RG_0RB---_0RF0LG_1LG0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LG_0LB---_0LF0RG_1RG0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_13 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RG_0RD1LE_0LA---_0LB0RC_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LG_0LD1RE_0RA---_0RB0LC_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16380_14 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RG_0RD1LE_0LA---_0LB0RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LG_0LD1RE_0RA---_0RB0LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
