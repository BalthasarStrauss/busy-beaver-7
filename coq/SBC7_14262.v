(* SBC7_14262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14262_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD1RC_1LE1RB_0LA---_0LG0LC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0LD_1LA---_0LF1LA_0LG0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE0RD_1RA---_0RF1RA_0RG0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF0LG_0LC0RF_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF0RG_0RC0LF_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF0RB_0LG0RA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF0LB_0RG0LA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF0RB_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF0LB_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RA_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LA_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RA_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LA_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LA_1RC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LB_1LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14262_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LG_0LC0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RG_0RC0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14262_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA---_0LF1LG_0LC0RF_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA---_0RF1RG_0RC0LF_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
