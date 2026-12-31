(* SBC7_14225.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14225) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RA_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LA_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LD_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LD_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RE_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LE_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14225_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14225_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LF_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14225_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RE0LD_1LA---_1RB1LG_0LC0RF_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LE0RD_1RA---_1LB1RG_0RC0LF_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
