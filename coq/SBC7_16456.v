(* SBC7_16456.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16456) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_03 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_05 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0LA0RC_0LA0RE_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0RA0LC_0RA0LE_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0RG0RC_0LA0RE_0LB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0LG0LC_0RA0LE_0RB0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0RG0RC_0LA0RE_0LB1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0LG0LC_0RA0LE_0RB1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0RG0RC_0LA0RE_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0LG0LC_0RA0LE_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LE_0RG0RC_0LA0RE_0LB1RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RE_0LG0LC_0RA0LE_0RB1LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LG_0LA0RE_---1LD_0LB0RG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RG_0RA0LE_---1RD_0RB0LG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LG_0LA0RE_---1LD_0LB1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RG_0RA0LE_---1RD_0RB1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LG_0LA0RE_---1LD_0LB1LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RG_0RA0LE_---1RD_0RB1RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LG_0LA0RE_---1LD_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RG_0RA0LE_---1RD_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16456_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD1LG_0LA0RE_---1LD_0LB1RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD1RG_0RA0LE_---1RD_0RB1LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
