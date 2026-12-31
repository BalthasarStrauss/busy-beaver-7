(* SBC7_16459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_---0RC_0LA0RE_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_---0LC_0RA0LE_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_---0RC_0LA0RE_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_---0LC_0RA0LE_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_---0RC_0LA0RE_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_---0LC_0RA0LE_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_---0RC_0LA0RE_0LB1LG_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_---0LC_0RA0LE_0RB1RG_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LA0RC_0LA0RE_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RA0LC_0RA0LE_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LB0RC_0LA0RE_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RB0LC_0RA0LE_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LG0RC_0LA0RE_0LB0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RG0LC_0RA0LE_0RB0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LG0RC_0LA0RE_0LB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RG0LC_0RA0LE_0RB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16459_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LG0RC_0LA0RE_0LB1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RG0LC_0RA0LE_0RB1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LG0RC_0LA0RE_0LB1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RG0LC_0RA0LE_0RB1RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0LG0RC_0LA0RE_0LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0RG0LC_0RA0LE_0RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0RA0RC_0LA0RE_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0LA0LC_0RA0LE_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16459_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0RB0RC_0LA0RE_0LB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0LB0LC_0RA0LE_0RB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0RC0RC_0LA0RE_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0LC0LC_0RA0LE_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16459_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD1LE_0RD0RC_0LA0RE_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_1RD1RE_0LD0LC_0RA0LE_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
